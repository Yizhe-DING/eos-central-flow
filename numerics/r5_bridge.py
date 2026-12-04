"""Arbitrary-precision replay of review/r4_bridge_checks.py (TASK-R5 §6.6).

Run python3 numerics/r5_bridge.py in a committed local checkout. Outputs are
one JSON line per precision and parameter cell, plus a rebuildable .done list.
Only the Python standard library is needed. There are no random draws.
"""

import argparse
from decimal import Decimal as D, localcontext
import fcntl
import json
import os
from pathlib import Path
import subprocess
import tempfile

from r3_action import pi, potential, turning_point

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_OUTPUT = Path(__file__).with_suffix('.jsonl')
ZERO, ONE, TWO = map(D, (0, 1, 2))


def cases():
    for a, lam in [('0.15', '1'), ('0.25', '1'), ('0.2', '0.5'), ('0.2', '1.5')]:
        for inv_eps in [10000, 100000]:
            yield 'stable', {'a': a, 'lam': lam}, inv_eps
    for h1 in ['0', '1', '-2']:
        yield 'drive', {'phi': '0.1', 'h1': h1}, 100000
    for lam in ['0.5', '1.5']:
        for c in ['0', '1', '3']:
            for inv_eps in [10000, 100000]:
                yield 'rotation', {'lam': lam, 'c': c}, inv_eps
    for bend in ['0', '1', '2']:
        for inv_eps in [10000, 100000]:
            yield 'curve', {'bend': bend}, inv_eps


def stable_samples(eps, steps, a=ZERO, lam=ONE, phi=ZERO, h1=ZERO):
    delta = eps.sqrt()
    x, w, y = delta, ZERO, ZERO
    for k in range(steps + 1):
        sy = 1 + 2*y
        sharp_offset = y + y*y
        x2 = x*x
        if k % (steps//10) == 0:
            yield x2/eps, sharp_offset/delta, sy, sy*sy
        if k < steps:
            x, w, y = (-(1+sharp_offset)*x - 3*phi*x2 - 2*a*x*w - eps*h1,
                       (1-lam)*w - a*x2,
                       y - sy*x2/2 + eps)


def sincos(angle):
    # Here angle is just the frame rotation during one GD step, |angle| < 0.001.
    if angle == 0:
        return ZERO, ONE
    s, c = angle, ONE
    ds, dc = angle, ONE
    square = -angle*angle
    j = 0
    while True:
        j += 2
        ds *= square / (j*(j+1))
        dc *= square / ((j-1)*j)
        ns, nc = s+ds, c+dc
        if ns == s and nc == c:
            return ns, nc
        s, c = ns, nc


def rotation_samples(eps, steps, c, lam):
    delta = eps.sqrt()
    x, w, r, z = delta, ZERO, ZERO, ZERO
    for k in range(steps + 1):
        sharp_offset = r + r*r
        if k % (steps//10) == 0:
            yield x*x/eps, sharp_offset/delta, 1+z, ONE
        if k < steps:
            dz = eps*(1+r) - c*x*w*(2+sharp_offset-lam)
            r, z = r + eps*(1+z) - (1+2*r)*x*x/2, z + dz
            # Apply ambient GD in the old frame, then project its output onto
            # the frame at z+dz. This is the reviewer's Cartesian step exactly.
            old_x, old_w = -(1+sharp_offset)*x, (1-lam)*w
            sine, cosine = sincos(c*dz)
            x, w = cosine*old_x + sine*old_w, -sine*old_x + cosine*old_w


def curved_samples(eps, steps, bend, digits):
    delta = eps.sqrt()
    p, q, y = ZERO, delta, ZERO
    tol = ONE.scaleb(2-digits)
    for k in range(steps + 1):
        # Orthogonal projection: (p-y) + bend*y*(q-bend*y²/2) = 0.
        for _ in range(30):
            slope = bend*y
            f = (p-y) + slope*(q-slope*y/2)
            derivative = -1 + bend*q - 3*slope*slope/2
            dy = f/derivative
            y -= dy
            if abs(dy) <= tol:
                break
        else:
            raise ArithmeticError('normal projection failed')
        slope = bend*y
        jac = (1+slope*slope).sqrt()
        x = (q - slope*y/2 - slope*(p-y))/jac
        sharp_offset = y+y*y
        sy = 1+2*y
        if k % (steps//10) == 0:
            yield x*x/eps, sharp_offset/delta, sy, sy*sy
        if k < steps:
            tangent = (sy*x*x/2-eps)/(jac*(1-bend*x/jac**3))
            normal = (2+sharp_offset)*x
            p, q = p - (tangent-slope*normal)/jac, q - (slope*tangent+normal)/jac


def trapezoid_action(q, u, b, d, digits, circle_constant):
    # v = log(|x|/sqrt(eps)) - log(2*b/d)/2 translates the potential
    # minimum to zero. The 3000 vertices (2999 cells) match the referee grid.
    v = (q*d/(2*b)).ln()/2
    level = u*u/(2*b) + potential(v)
    if level <= 0:
        raise ArithmeticError('a positive action is needed for the log fit')
    left, right = (turning_point(level, side, digits) for side in (-1, 1))
    h = (right-left)/2999
    ratio = (2*h).exp()
    exp2v = (2*left).exp()
    area = ZERO
    for j in range(1, 2999):
        exp2v *= ratio
        v = left + j*h
        # Both turning-point momenta vanish; only interior nodes enter the sum.
        square = 2*b*(level - (exp2v-1)/2 + v)
        area += square.sqrt()
    return h*area/circle_constant


def compute(case, digits):
    model, parameters, inv_eps = case
    with localcontext() as ctx:
        ctx.prec = digits
        eps, steps = ONE/inv_eps, inv_eps//2
        args = {key: D(value) for key, value in parameters.items()}
        prediction = ZERO
        if model == 'rotation':
            samples = rotation_samples(eps, steps, **args)
        elif model == 'curve':
            samples = curved_samples(eps, steps, **args, digits=digits)
        else:
            samples = stable_samples(eps, steps, **args)
            if model == 'stable':
                prediction = -8*args['a']**2/args['lam']
            else:
                prediction = -36*args['phi']**2
        circle_constant = pi()
        areas = [trapezoid_action(*sample, digits, circle_constant) for sample in samples]
        # The 11 sample times are j/20, j=0,...,10; the mean time is 1/4.
        centered = [D(j-5)/20 for j in range(11)]
        if len(areas) != len(centered):
            raise ArithmeticError('sample grid is incomplete')
        slope = sum(t*area.ln() for t, area in zip(centered, areas))/sum(t*t for t in centered)
        return {'model': model, 'params': parameters, 'inv_epsilon': inv_eps,
                'digits': digits, 'kappa': str(prediction), 'slope': str(slope),
                'actions': [str(a) for a in areas]}


def source_commit():
    paths = ['numerics/r5_bridge.py', 'numerics/r3_action.py']
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=ROOT, text=True).strip()
    sha = git('log', '-1', '--format=%H', '--', *paths)
    if not sha or any(git('rev-parse', f'{sha}:{p}') != git('hash-object', p) for p in paths):
        raise RuntimeError('commit the numerical sources before recording results')
    return sha


def write_manifest(path, keys):
    with tempfile.NamedTemporaryFile('w', dir=path.parent, delete=False) as tmp:
        for key in sorted(keys):
            print(key, file=tmp)
        tmp.flush()
        os.fsync(tmp.fileno())
    os.replace(tmp.name, path)


def run(output, digits):
    sha = source_commit()
    manifest = output.with_suffix('.done')
    if output == manifest:
        raise ValueError('output must have an extension other than .done')
    output.parent.mkdir(exist_ok=True, parents=True)
    with output.open('a+b') as out:
        fcntl.flock(out, fcntl.LOCK_EX)
        out.seek(0)
        keys = set()
        while True:
            start = out.tell()
            line = out.readline()
            if not line:
                break
            if not line.endswith(b'\n'):
                # A crash while writing the last cell leaves an incomplete row.
                out.truncate(start)
                break
            row = json.loads(line)
            if row['source_commit'] != sha or row['cell'] in keys:
                raise ValueError('source version mismatch or duplicate cell in output')
            keys.add(row['cell'])
        write_manifest(manifest, keys)
        for case in cases():
            model, parameters, inv_eps = case
            for prec in digits:
                key = '/'.join([model, *(f'{k}={v}' for k,v in parameters.items()),
                                str(inv_eps), str(prec)])
                if key in keys:
                    continue
                row = compute(case, prec)
                row.update(cell=key, source_commit=sha, seed='deterministic-unit',
                           time_horizon='0.5', trapezoid_vertices=3000)
                out.write((json.dumps(row, separators=(',', ':'))+'\n').encode())
                out.flush()
                os.fsync(out.fileno())
                keys.add(key)
                write_manifest(manifest, keys)
                print(f'{key}  {row["slope"][:16]}', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=DEFAULT_OUTPUT)
    parser.add_argument('--digits', type=int, nargs='+', default=[60,80])
    options = parser.parse_args()
    if min(options.digits) < 1:
        parser.error('decimal precision must be positive')
    run(options.output, options.digits)
