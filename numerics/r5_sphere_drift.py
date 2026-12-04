"""Drift of original Cartesian GD near the unit sphere (R5-03 §4).

Run python3 -B numerics/r5_sphere_drift.py from the repository root.
Each completed (epsilon, precision) cell is durable and independently replayable.
"""
import argparse
from decimal import Decimal as D, localcontext
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess

from r3_action import integrate
from r5_bridge import write_manifest


Z, O = D(0), D(1)
U0, LAT_RADIUS = D("0.6"), D("0.8")


def geometry(point):
    radius = sum(z*z for z in point).sqrt()
    n = tuple(z/radius for z in point)
    return radius, n


def loss(point, eps):
    r, (_, v, u) = geometry(point)
    return (2+u-U0)*(r-1)**2/2 + eps*(-(u-U0)-LAT_RADIUS*v)


def gradient(point, eps):
    r, n = geometry(point)
    _, v, u = n
    if not (D("0.75") < r < D("1.25") and n[0] > 0):
        raise ArithmeticError("step outside the sphere annulus or chart")
    x = r-1
    # grad(u)=(e3-u*n)/r, grad(v)=(e2-v*n)/r, grad(r)=n.
    weight_u = (x*x/2-eps)/r
    weight_v = -eps*LAT_RADIUS/r
    radial = (2+u-U0)*x-weight_u*u-weight_v*v
    return radial*n[0], radial*v+weight_v, radial*u+weight_u


def center(t):
    cosh = (t.exp()+(-t).exp())/2
    tanh = (t.exp()-(-t).exp())/(2*cosh)
    return LAT_RADIUS/cosh, LAT_RADIUS*tanh, U0


def prediction(t):
    log_cosh = ((t.exp()+(-t).exp())/2).ln()
    covariant = 32*t/25 - 221*log_cosh/125
    return covariant, covariant+log_cosh


def check_derivatives(digits):
    h = O.scaleb(-(digits//6))
    tol = 10*O.scaleb(-(digits//4))
    point, eps = [D("0.79"), D("0.14"), D("0.64")], D(".011")
    errors = []
    for i, exact in enumerate(gradient(point, eps)):
        plus, minus = point.copy(), point.copy()
        plus[i] += h
        minus[i] -= h
        errors.append(abs((loss(plus, eps)-loss(minus, eps))/(2*h)-exact))
    if max(errors) > tol:
        raise ArithmeticError("off-axis Cartesian gradient mismatch")

    # Unit-speed great circle through the t=1 center in the increasing-u
    # direction. Rational parametrization has speed 1 and zero intrinsic
    # acceleration at the origin. Both scalar fields are affine in (u,v).
    n = center(O)
    direction = tuple(((1 if i == 2 else 0)-U0*z)/LAT_RADIUS for i,z in enumerate(n))
    def scalars(offset):
        g = tuple(((1-offset**2/4)*z+offset*w)/(1+offset**2/4)
                  for z,w in zip(n,direction))
        return 2+g[2]-U0, -(g[2]-U0)-LAT_RADIUS*g[1]
    geodesic = [(a-2*b+c)/(h*h) for a,b,c in zip(scalars(h),scalars(Z),scalars(-h))]
    hessian_errors = [abs(geodesic[0]+U0), abs(geodesic[1]-U0-LAT_RADIUS*n[1])]
    if max(hessian_errors) > tol:
        raise ArithmeticError("intrinsic Hessian mismatch")
    return max(errors), max(hessian_errors)


def calculate(nsteps, digits):
    with localcontext() as ctx:
        ctx.prec = digits
        grad_error, hess_error = check_derivatives(digits)
        eps = O/nsteps
        delta = eps.sqrt()
        point = tuple((1+delta)*z for z in center(Z))
        samples = []
        for k in range(nsteps+1):
            if k % (nsteps//10) == 0:
                t = eps*k
                r, n = geometry(point)
                _, v, u = n
                d = 1-u*u
                beta = d-LAT_RADIUS*u*v
                if beta <= 0 or d <= 0 or n[0] <= 0:
                    raise ArithmeticError("sample outside the positive chart")
                physical_action = (((r-1)/delta)**2, (u-U0)/delta, beta, d)
                area, _, quad_diff, lower, upper, _, _ = integrate(physical_action, digits)
                if not samples:
                    initial = area
                observed = (area/initial).ln()
                covariant, raw = prediction(t)
                samples.append(dict(t=str(t), action=str(area), log_ratio=str(observed),
                                    covariant=str(covariant), coordinate_partial=str(raw),
                                    covariant_error=str(observed-covariant),
                                    raw_error=str(observed-raw), quad_128_64=str(quad_diff),
                                    chord_lower=str(lower), midpoint_upper=str(upper)))
            if k < nsteps:
                point = tuple(z-g for z,g in zip(point,gradient(point,eps)))
        return dict(inv_epsilon=nsteps, digits=digits, slow_time="1", seed="E=0, (1+sqrt(epsilon))*(4/5,0,3/5)",
                    max_gradient_check_error=str(grad_error), max_hessian_check_error=str(hess_error),
                    samples=samples)


def source_info():
    root = Path(__file__).resolve().parents[1]
    paths = ["numerics/r5_sphere_drift.py","numerics/r3_action.py","numerics/r5_bridge.py"]
    def git(*args):
        return subprocess.check_output(["git",*args],cwd=root,text=True).strip()
    # The base revision identifies the repository during the run, including
    # when the new script is awaiting its first green commit. Hash every
    # numerical source so the precise code can be checked out and replayed.
    revision = git("rev-parse","HEAD")
    for path in paths[1:]:
        if git("rev-parse",f"{revision}:{path}") != git("hash-object",path):
            raise RuntimeError("formal output requires committed dependencies")
    return revision, {p:hashlib.sha256((root/p).read_bytes()).hexdigest() for p in paths}


def run(output, steps, precisions):
    revision, hashes = source_info()
    manifest = output.with_suffix(".done")
    if manifest == output:
        raise ValueError("the data file must differ from its manifest")
    output.parent.mkdir(parents=True,exist_ok=True)
    with output.open("a+b") as out:
        fcntl.flock(out,fcntl.LOCK_EX)
        out.seek(0)
        keys = set()
        while True:
            start = out.tell()
            line = out.readline()
            if not line:
                break
            if not line.endswith(b"\n"):
                out.truncate(start)
                break
            row = json.loads(line)
            if row["source_sha256"] != hashes or row["cell"] in keys:
                raise ValueError("incompatible version or duplicate cell")
            keys.add(row["cell"])
        write_manifest(manifest,keys)
        for n in steps:
            for digits in precisions:
                key = f"sphere/{n}/{digits}"
                if key in keys:
                    continue
                row = calculate(n,digits)
                row.update(cell=key,source_base_commit=revision,source_sha256=hashes)
                out.write((json.dumps(row,separators=(",",":"))+"\n").encode())
                out.flush()
                os.fsync(out.fileno())
                keys.add(key)
                write_manifest(manifest,keys)
                print(key,row["samples"][-1]["covariant_error"][:16],flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,default=Path(__file__).with_suffix(".jsonl"))
    parser.add_argument("--steps",type=int,nargs="+",default=[10000,100000,1000000])
    parser.add_argument("--digits",type=int,nargs="+",default=[50,75])
    args = parser.parse_args()
    if any(n < 10 or n%10 for n in args.steps) or min(args.digits) < 40:
        parser.error("steps must be positive multiples of 10 and precision at least 40")
    run(args.output,args.steps,args.digits)
