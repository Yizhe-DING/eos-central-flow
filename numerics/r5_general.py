"""Euclidean polynomial GD, arbitrary-precision action and integrated drift (R5-M1).

From the repository root run python3 numerics/r5_general.py. Each finished
trajectory has a JSON line, an atomically replaced manifest, and source revision.
"""
import argparse
from dataclasses import dataclass, replace
from decimal import Decimal as D, localcontext
import fcntl
import json
import os
from pathlib import Path
import subprocess

from r3_action import integrate
from r5_bridge import write_manifest


Z, O = D(0), D(1)


@dataclass(frozen=True)
class Model:
    radius: D
    c: D
    d: D
    sheet: bool
    spin: bool
    omega: D
    f: D
    phi: D
    psi: D
    a1: D
    a2: D
    b: D
    h1: D
    h2: D
    rho: D = Z
    lam1: D = D('0.5')
    lam2: D = D('1.5')


def models():
    poly = Model(D(8), Z, O, False, False, O, Z, Z, Z, Z, Z, Z, Z, Z)
    sheet = replace(poly, radius=D(3), c=O, d=Z, sheet=True, omega=Z,
                    f=D('0.6'), psi=O/16)
    moving = replace(sheet, omega=O)
    stable = replace(moving, spin=True, a1=O/8, a2=-O/7, phi=O/10)
    mixed = replace(stable, c=D('0.8'), d=D('0.6'), b=O/4, h1=-O/5, h2=O/3, rho=O/4)
    return {
        'polynomial_radial': poly, 'curved_sheet': sheet, 'two_tangents': moving,
        'two_stable_rotating': stable, 'combined': mixed,
        'combined_no_drive': replace(mixed, b=Z, h1=Z, h2=Z),
        'combined_uniform_slope': replace(mixed, rho=Z),
        'combined_fixed_frame': replace(mixed, spin=False),
        'combined_no_cubic_couplings': replace(mixed, a1=Z, a2=Z),
    }


def features(m, state):
    x, y, p, q, u, v = state
    R = m.radius
    P = (x*x + y*y - R*R)/(2*R)
    # The polynomial prefactor agrees with R/hypot(x,y) through quadratic
    # order in a radial displacement. The scalar P itself is left uncorrected.
    if m.spin:
        z = P/R
        K = (1-z+3*z*z/2)/R
        B = K*(x*p+y*q)
        W = K*(x*q-y*p)
    else:
        K = Z
        B, W = p, q
    L = m.c*B + m.d*P
    H = -m.d*B + m.c*P
    A = (u*u+v*v-1)/2 if m.sheet else u-1
    s = 2+(1+m.rho*v)*A+A*A
    return P, K, L, W, H, A, s


def loss(m, state, eps):
    x,y,p,q,u,v = state
    _,_,L,W,H,A,s = features(m,state)
    return (s*L**2/2 + m.lam1*W**2/2 + m.lam2*H**2/2 + m.phi*L**3
            + m.psi*L**4 + (m.a1*W+m.a2*H)*L**2
            + eps*(-A-m.f*v-m.omega*m.radius*y+m.b*L+m.h1*W+m.h2*H))


def gradient(m, state, eps):
    x,y,p,q,u,v = state
    R = m.radius
    P,K,L,W,H,A,s = features(m,state)
    sq = L*L
    gL = (s + 3*m.phi*L+4*m.psi*sq + 2*(m.a1*W+m.a2*H))*L + eps*m.b
    gW = m.lam1*W + m.a1*sq + eps*m.h1
    gH = m.lam2*H + m.a2*sq + eps*m.h2
    gB, gP = m.c*gL - m.d*gH, m.d*gL + m.c*gH
    if m.spin:
        # Chain rule for polynomial K(P)*(xp+yq, xq-yp).
        Kprime = (-1+3*P/R)/(R*R)
        gP += Kprime*(gB*(x*p+y*q)+gW*(x*q-y*p))
        gx = gP*x/R + K*(gB*p+gW*q)
        gy = gP*y/R + K*(gB*q-gW*p)
        gp = K*(gB*x-gW*y)
        gq = K*(gB*y+gW*x)
    else:
        gx, gy, gp, gq = gP*x/R, gP*y/R, gB, gW
    gA = (1+m.rho*v+2*A)*sq/2-eps
    gu, gv = (gA*u, gA*v) if m.sheet else (gA, Z)
    return gx, gy-eps*m.omega*R, gp, gq, gu, gv + m.rho*A*sq/2-eps*m.f


def check_gradient(m, digits):
    # Independent finite differences of the written scalar polynomial at an
    # off-manifold, off-axis point (all six Cartesian derivative components).
    state = [m.radius+O/9, O/7, -O/11, O/5, D('1.04'), -O/8]
    eps = O/1000
    step = O.scaleb(-(digits//3))
    exact = gradient(m,state,eps)
    for i, expected in enumerate(exact):
        plus, minus = state.copy(), state.copy()
        plus[i] += step
        minus[i] -= step
        error = abs((loss(m,plus,eps)-loss(m,minus,eps))/(2*step)-expected)
        if error > O.scaleb(-(digits//2-2)):
            raise ArithmeticError(f'Cartesian gradient mismatch at component {i}: {error}')


def jets(m):
    # Physical unit normal coordinates (l,w,h) satisfy rho=d*l+c*h.
    # L=l+d*rho^2/(2R)+O(|xi|^4), H=h+c*rho^2/(2R)+O(|xi|^4).
    c, d, R = m.c, m.d, m.radius
    phi = m.phi + d**3/R
    a2 = m.a2 + c*d*d*(2 + m.lam2/2)/R
    psi = (m.psi + (2*d**6+m.lam2*c*c*d**4)/(8*R**2)
           + (3*m.phi*d**3+m.a2*c*d*d)/(2*R))
    effective = psi-m.a1**2/(2*m.lam1)-a2*a2/(2*m.lam2)
    return phi, psi, m.a1, a2, effective


def check_jets(m, digits):
    # Recover the ambient Taylor coefficients independently from the Cartesian
    # loss, on the line lv, by parity and from the stable directional gradients.
    h = O.scaleb(-(digits//8))
    def probe(z):
        return (m.radius+m.d*z, Z, m.c*z, Z, O, Z)
    gp, gm = (gradient(m,probe(z),Z) for z in (h,-h))
    vp, vm = (loss(m,probe(z),Z) for z in (h,-h))
    recovered = ((vp-vm)/(2*h**3), ((vp+vm)/2-h*h)/h**4,
                 (gp[3]+gm[3])/(2*h*h),
                 (m.c*(gp[0]+gm[0])-m.d*(gp[2]+gm[2]))/(2*h*h))
    tol = 10*O.scaleb(-(digits//5))
    if max(abs(x-y) for x,y in zip(recovered,jets(m))) > tol:
        raise ArithmeticError('normal jets fail independent parity checks')


def cosh(t):
    return (t.exp()+(-t).exp())/2


def tanh(t):
    e = (2*t).exp()
    return (e-1)/(e+1)


def prediction(m, time):
    phi,_,_,_,effective = jets(m)
    base = 8*effective - 18*phi*phi
    if not m.sheet:
        return 2*base*time  # s_nn=2, h_nn=0, b=1.
    # z=sin(zeta)=tanh(f*t), J=1+rho*z. The instantaneous prediction is
    # 1+2(1+f*z)(J-3/2+base/J)+(log J)'. Integrate it in closed form.
    c = cosh(m.f*time)
    if not m.rho:
        return time+2*(base-O/2)*(time+c.ln())
    z = tanh(m.f*time)
    r, f = m.rho, m.f
    log_J = (1+r*z).ln()
    int_z = c.ln()/f
    int_z2 = time-z/f
    int_inv_J = (time-r*(c.ln()+log_J)/f)/(1-r*r)
    weighted_inv = f*time/r+(1-f/r)*int_inv_J
    return (time + 2*(-time/2+(r-f/2)*int_z+f*r*int_z2
                      + base*weighted_inv) + log_J)


def observe(m, state, eps, delta, digits):
    x,y,p,q,u,v = state
    radius = (x*x+y*y).sqrt()
    cos_theta, sin_theta = x/radius, y/radius
    B = p*cos_theta+q*sin_theta if m.spin else p
    active = m.c*B+m.d*(radius-m.radius)
    if m.sheet:
        base_radius = (u*u+v*v).sqrt()
        J = 1+m.rho*v/base_radius
        b = J*(1+m.f*v/base_radius)
        A = (base_radius**2-1)/2
    else:
        J, b, A = O, O, u-1
    # The center at the projected critical point uses s=2 and h_v.
    force = m.b - m.omega*m.radius*sin_theta*m.d
    qseed = ((active+eps*force/2)/delta)**2
    momentum = ((1+m.rho*v)*A+A*A)/delta
    area,_,quad_diff,lo,hi,_,_ = integrate((qseed,momentum,b,J*J), digits)
    return area,quad_diff,lo,hi


def calculate(name, inv_eps, digits):
    with localcontext() as ctx:
        ctx.prec=digits
        m = models()[name]
        check_gradient(m,digits)
        check_jets(m,digits)
        eps = O/inv_eps
        delta = eps.sqrt()
        state = (m.radius+m.d*delta,Z,m.c*delta,Z,O,Z)
        steps = inv_eps//2
        samples = []
        for k in range(steps+1):
            if k % (steps//10) == 0:
                t = k*eps
                area,diff,lo,hi = observe(m,state,eps,delta,digits)
                if k == 0:
                    initial = area
                pred = prediction(m,t)
                measured = (area/initial).ln()
                samples.append({'t':str(t),'action':str(area),'log_ratio':str(measured),
                                'pred_log_ratio':str(pred),'log_error':str(measured-pred),
                                'quad_128_minus_64':str(diff),'chord_lower':str(lo),
                                'midpoint_upper':str(hi)})
            if k < steps:
                grad = gradient(m,state,eps)
                state = tuple(a-g for a,g in zip(state,grad))
        phi,psi,a1,a2,effective=jets(m)
        return {'model':name, 'digits':digits, 'inv_epsilon':inv_eps,
                'seed':'deterministic unit active amplitude', 'horizon':'0.5',
                'phi':str(phi), 'psi':str(psi),'a1':str(a1),'a2':str(a2),
                'psi_eff':str(effective), 'samples':samples}


def revision():
    root = Path(__file__).resolve().parents[1]
    paths = ['numerics/r5_general.py','numerics/r5_bridge.py','numerics/r3_action.py']
    def git(*args):
        return subprocess.check_output(['git',*args],cwd=root,text=True).strip()
    sha=git('log','-1','--format=%H','--',*paths)
    if not sha or any(git('rev-parse',f'{sha}:{p}') != git('hash-object',p) for p in paths):
        raise RuntimeError('record results from the committed numerical sources')
    return sha


def run(output, digits, inverse_steps):
    sha=revision()
    manifest=output.with_suffix('.done')
    if manifest==output:
        raise ValueError('output extension must differ from .done')
    output.parent.mkdir(parents=True,exist_ok=True)
    with output.open('a+b') as out:
        fcntl.flock(out,fcntl.LOCK_EX)
        out.seek(0)
        keys=set()
        while True:
            start=out.tell()
            line=out.readline()
            if not line:
                break
            if not line.endswith(b'\n'):
                out.truncate(start)
                break
            row=json.loads(line)
            if row['source_commit']!=sha or row['cell'] in keys:
                raise ValueError('incompatible source or duplicate cell')
            keys.add(row['cell'])
        write_manifest(manifest,keys)
        for name in models():
            for n in inverse_steps:
                for prec in digits:
                    key=f'{name}/{n}/{prec}'
                    if key in keys:
                        continue
                    row=calculate(name,n,prec)
                    row.update(cell=key,source_commit=sha)
                    out.write((json.dumps(row,separators=(',',':'))+'\n').encode())
                    out.flush()
                    os.fsync(out.fileno())
                    keys.add(key)
                    write_manifest(manifest,keys)
                    print(key, row['samples'][-1]['log_error'][:16],flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=Path(__file__).with_suffix('.jsonl'))
    parser.add_argument('--digits',type=int,nargs='+',default=[50,75])
    parser.add_argument('--inverse-steps',type=int,nargs='+',default=[10000,100000])
    opts=parser.parse_args()
    if min(opts.digits)<32 or any(n<20 or n%20 for n in opts.inverse_steps):
        parser.error('use at least 32 decimal digits and multiples of 20 for inverse steps')
    run(opts.output,opts.digits,opts.inverse_steps)
