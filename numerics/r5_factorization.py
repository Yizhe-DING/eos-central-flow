"""Rank-one 3-by-2 matrix factorization under Euclidean GD (R5, stage D).

Run python3 numerics/r5_factorization.py after committing this source. The
record contains raw Cartesian samples, projected valley jets, and envelopes.
"""

import argparse
from decimal import Decimal as D, localcontext
import fcntl
import json
import os
from pathlib import Path
import subprocess

from r3_action import integrate, turning_point
from r5_bridge import write_manifest

ZERO, ONE, TWO = map(D, (0, 1, 2))
MODELS = ('q_tilt', 'p_tilt', 'repeated_top')


def basis():
    return [ONE/3, TWO/3, TWO/3], [D(3)/5, D(4)/5]


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def initialize(model, eps):
    u, v = basis()
    du, eu, dv = [TWO/3, ONE/3, -TWO/3], [-TWO/3, TWO/3, -ONE/3], [-D(4)/5, D(3)/5]
    if model == 'repeated_top':
        a, b = TWO.sqrt(), ZERO
    else:
        a, b = (D(9)/5).sqrt(), (ONE/5).sqrt()
    # Normalized active amplitude is one. All stable directions are seeded.
    # For rank-zero data, both Q directions are active and P directions tangent.
    delta = eps.sqrt()
    if model == 'repeated_top':
        p = [a*x for x in u]
        q = [delta*(D(3)*x/5+D(4)*w/5) for x,w in zip(v,dv)]
    else:
        p = [(a+delta*b/TWO.sqrt())*x+eps*(w/5+z/7) for x,w,z in zip(u,du,eu)]
        q = [(b+delta*a/TWO.sqrt())*x+eps*w/6 for x,w in zip(v,dv)]
    m = ZERO if model == 'repeated_top' else D(3)/5
    matrix = [[m*x*y for y in v] for x in u]
    return p, q, matrix


def penalty(model, p, q):
    if model == 'q_tilt':
        return [ZERO]*len(p), q
    if model == 'p_tilt':
        return p, [ZERO]*len(q)
    u, _ = basis()
    return [x-2*TWO.sqrt()*z for x,z in zip(p,u)], [ZERO]*len(q)


def residual(p, q, matrix):
    return [[x*y-m for y,m in zip(q,row)] for x,row in zip(p,matrix)]


def gradient(model, p, q, matrix, eps):
    r = residual(p,q,matrix)
    hp, hq = penalty(model,p,q)
    gp = [dot(row,q)+eps*b for row,b in zip(r,hp)]
    gq = [dot(col,p)+eps*b for col,b in zip(zip(*r),hq)]
    return gp, gq


def loss(model, p, q, matrix, eps):
    r = residual(p,q,matrix)
    hp, hq = penalty(model,p,q)
    return (sum(x*x for row in r for x in row)+eps*(dot(hp,hp)+dot(hq,hq)))/2


def certify_gradient(model, matrix, digits):
    p, q, _ = initialize(model, ONE/100)
    eps, h = ONE/100, ONE.scaleb(-(digits//4))
    gp, gq = gradient(model,p,q,matrix,eps)
    for i, exact in enumerate([*gp,*gq]):
        state = p + q
        up, down = state.copy(), state.copy()
        up[i] += h
        down[i] -= h
        diff = (loss(model,up[:3],up[3:],matrix,eps)-loss(model,down[:3],down[3:],matrix,eps))/(2*h)
        if abs(exact-diff) > ONE.scaleb(-(digits//2)):
            raise ArithmeticError(f'matrix residual gradient mismatch in component {i}')


def project(pu, qv, m, start, digits):
    # The squared distance to (a,m/a) separates from off-axis components.
    # Any global minimizer lies within |a-pu| <= |qv-m/pu| by testing a=pu.
    radius = abs(qv-m/pu)
    lo, hi = pu-radius, pu+radius
    if lo <= 0 or 1-2*m*max(qv,ZERO)/lo**3+3*m*m/hi**4 <= 0:
        raise ArithmeticError('the projection bracket cannot certify a unique minimum')
    a = start
    for _ in range(24):
        b = m/a
        f = a-pu-(m/a**2)*(b-qv)
        fp = 1-2*m*qv/a**3+3*m*m/a**4
        step = f/fp
        a -= step
        if abs(step) < ONE.scaleb(3-digits):
            tol = ONE.scaleb(4-digits)
            if not lo-tol <= a <= hi+tol:
                raise ArithmeticError('normal projection escaped its certified bracket')
            return a, m/a
    raise ArithmeticError('normal projection failed to converge')


def jets(model, a, b):
    s, d, m = a*a+b*b, a*a-b*b, a*b
    j = 2*d/s.sqrt()
    sjj = 4-2*d*d/s**2
    if model == 'q_tilt':
        ht, hnn = -b*b/s.sqrt(), 2*b*b/s + b*b*d/s**2
    else:
        ht, hnn = a*a/s.sqrt(), 2*a*a/s - a*a*d/s**2
    phi, psi = m/s.sqrt(), m*m/(2*s**2)
    force = m/s.sqrt()  # grad h dotted with the unit active vector for either tilt
    work = -j*ht
    sig = 2*work/(j*j) if j else None
    kap = sig*(j*j-sjj/2+8*psi-18*phi*phi)-hnn if work > 0 else None
    return {'s':s,'grad_s':j,'s_nn':sjj,'grad_h':ht,'h_nn':hnn,'h_active':force,
            'phi':phi,'psi_eff':psi,'b_work':work,'sigma2':sig,'kappa':kap,
            'second_eigenvalue':max(a*a,b*b),'gap':min(a*a,b*b),
            'min_positive_eigenvalue':min(a*a,b*b)}


def sampled_hessian(model, p, q, matrix, eps):
    # The five eigenvalues follow from the two singular values of the 3x2
    # off-diagonal Hessian block. This is the actual Hessian of f_epsilon.
    aa = dot(q,q) + (ZERO if model=='q_tilt' else eps)
    bb = dot(p,p) + (eps if model=='q_tilt' else ZERO)
    cols = list(zip(*[[2*x*y-m for y,m in zip(q,row)] for x,row in zip(p,matrix)]))
    xx, yy, xy = dot(cols[0],cols[0]), dot(cols[1],cols[1]), dot(cols[0],cols[1])
    rad = ((xx-yy)**2+4*xy*xy).sqrt()
    singular_squares = [max(ZERO,(xx+yy-rad)/2), (xx+yy+rad)/2]
    spectrum=[aa]
    for lam in singular_squares:
        spread=((aa-bb)**2+4*lam).sqrt()
        spectrum.extend([(aa+bb-spread)/2,(aa+bb+spread)/2])
    return sorted(spectrum,reverse=True)


def probe_coefficients(model, a, b, matrix, digits):
    # Quartic g is sampled directly on a straight physical normal line. Its
    # odd/even polarizations at +/-z and +/-2z recover the entire scalar jet.
    u,v=basis()
    s=a*a+b*b
    z=ONE.scaleb(-(digits//8))
    def state(t):
        return [(a+t*b/s.sqrt())*x for x in u],[(b+t*a/s.sqrt())*x for x in v]
    def value(t):
        p,q=state(t)
        return loss(model,p,q,matrix,ZERO)
    g0=value(ZERO)
    v1,w1=value(z),value(-z)
    v2,w2=value(2*z),value(-2*z)
    even1=(v1+w1)/2-g0
    even2=(v2+w2)/2-g0
    psi=(even2-4*even1)/(12*z**4)
    phi=(v2-w2-2*(v1-w1))/(12*z**3)
    sharp=2*(even1-psi*z**4)/(z*z)
    # Test the x²-stable coupling by ±z centered differences of the ambient
    # gradient. Projection onto u-perp and v-perp returns all three components.
    gplus=gradient(model,*state(z),matrix,ZERO)
    gminus=gradient(model,*state(-z),matrix,ZERO)
    gzero=gradient(model,*state(ZERO),matrix,ZERO)
    mixed=[]
    for gp,gm,base,axis in zip(gplus,gminus,gzero,[u,v]):
        vec=[(x+y-2*v)/(2*z*z) for x,y,v in zip(gp,gm,base)]
        along=dot(vec,axis)
        mixed.append(sum((x-along*v)**2 for x,v in zip(vec,axis)))
    effective=psi-mixed[0]/(2*b*b)-mixed[1]/(2*a*a)
    if max(abs(sharp-s),abs(phi-a*b/s.sqrt()),abs(effective-a*a*b*b/(2*s**2)),
           *(v.sqrt() for v in mixed))>ONE.scaleb(-(digits//3)):
        raise ArithmeticError('matrix loss/gradient probes disagree with the projected jets')
    return {'probe_s':sharp,'probe_phi':phi,'probe_psi_eff':effective,
            'probe_mixed_P_norm':mixed[0].sqrt(),'probe_mixed_Q_norm':mixed[1].sqrt()}


def decimals(row):
    return {k:str(v) if isinstance(v,D) else v for k,v in row.items()}


def predicted_turns(action, b, d, digits):
    # Invert the continuous action at the frozen central point. Use the same
    # 128-node integration and independent area bounds as the observations.
    def residual_at(level):
        u = (2*b*level).sqrt()
        return integrate((2*b/d,u,b,d),digits)[0]-action
    old, old_res = ZERO,-action
    level = action*(2/b).sqrt()
    for _ in range(20):
        res = residual_at(level)
        if abs(res) <= action*ONE.scaleb(7-digits):
            offset = (2*b/d).sqrt()
            return [offset*turning_point(level,side,digits).exp() for side in (-1,1)]
        trial = level-res*(level-old)/(res-old_res)
        old, old_res, level = level,res,trial
    raise ArithmeticError('action inversion failed')


def calculate(model, inv_eps, digits):
    with localcontext() as ctx:
        ctx.prec = digits
        eps, steps = ONE/inv_eps, inv_eps//2
        delta = eps.sqrt()
        p, q, matrix = initialize(model,eps)
        certify_gradient(model,matrix,digits)
        u, v = basis()
        m = ZERO if model=='repeated_top' else D(3)/5
        a = (D(9)/5).sqrt()
        core = jets(model,a,m/a) if m else None
        samples, windows = [], []
        stride = steps//10
        bounds = []
        initial = None
        for k in range(steps+1):
            # Envelope of the demodulated even subsequence in each slow-time bin.
            if k%2==0:
                time = k*eps
                if m:
                    pu,qv = dot(p,u),dot(q,v)
                    a,b = project(pu,qv,m,a,digits)
                    s = a*a+b*b
                    normal = ((pu-a)*b+(qv-b)*a)/s.sqrt()
                    amplitude = abs(normal+eps*m/(s*s.sqrt()))/delta
                else:
                    s = dot(p,p)
                    amplitude = dot(q,q).sqrt()/delta
                if not bounds:
                    bounds=[amplitude,amplitude]
                bounds=[min(bounds[0],amplitude),max(bounds[1],amplitude)]
                if k%stride==0:
                    obs={'t':str(time),'p':list(map(str,p)),'q':list(map(str,q)),
                         'active_amplitude':str(amplitude),'s':str(s),
                         'actual_loss_hessian_eigenvalues':list(map(str,sampled_hessian(model,p,q,matrix,eps)))}
                    if m:
                        j=jets(model,a,b)
                        obs.update(decimals(j))
                        obs.update(decimals(probe_coefficients(model,a,b,matrix,digits)))
                        obs.update(alpha=str(a),beta=str(b),
                                   p_off_axis=str(sum((x-pu*y)**2 for x,y in zip(p,u)).sqrt()),
                                   q_off_axis=str(sum((x-qv*y)**2 for x,y in zip(q,v)).sqrt()))
                        if model=='q_tilt':
                            # V(log amplitude) uses coefficients at the projected
                            # critical point. The raw momentum uses actual s(a,b).
                            work,d0=core['b_work'],core['grad_s']**2
                            I,_,diff,lo,hi,_,_=integrate((amplitude**2,(s-2)/delta,work,d0),digits)
                            if initial is None:
                                initial=I
                            pred_log=core['kappa']*time
                            obs.update(decimals({'action':I,'log_action_ratio':(I/initial).ln(),
                                    'pred_log_action_ratio':pred_log,'quad_128_minus_64':diff,
                                    'area_lower':lo,'area_upper':hi}))
                    else:
                        hp,_=penalty(model,p,q)
                        obs.update(gap='0',top_multiplicity=2,second_eigenvalue=str(s),
                                   b_work=str(-2*dot(p,hp)),kappa=None,
                                   q_active_components=[str(dot(q,v)),str(dot(q,[-v[1],v[0]]))])
                    samples.append(obs)
                    if k:
                        window={'t_left':str(time-stride*eps),'t_right':str(time),
                                'measured_min':str(bounds[0]),'measured_max':str(bounds[1])}
                        if model=='q_tilt':
                            midpoint=time-stride*eps/2
                            expected=initial*(core['kappa']*midpoint).exp()
                            vals=predicted_turns(expected,core['b_work'],core['grad_s']**2,digits)
                            window.update(pred_min=str(vals[0]),pred_max=str(vals[1]))
                        windows.append(window)
                        bounds=[amplitude,amplitude]
            if k<steps:
                gp,gq=gradient(model,p,q,matrix,eps)
                p=[x-y for x,y in zip(p,gp)]
                q=[x-y for x,y in zip(q,gq)]
        result={'model':model,'inv_epsilon':inv_eps,'digits':digits,'seed':'fixed rational directions',
                'horizon':'0.5','matrix':[[str(x) for x in row] for row in matrix],
                'critical_point':decimals(core) if core else None,'samples':samples,'windows':windows}
        if model=='q_tilt':
            ts=[D(z['t'])-ONE/4 for z in samples]
            result['fitted_slope']=str(sum(t*D(z['log_action_ratio']) for t,z in zip(ts,samples))/sum(t*t for t in ts))
        return result


def source_commit():
    root=Path(__file__).resolve().parents[1]
    paths=['numerics/r5_factorization.py','numerics/r3_action.py','numerics/r5_bridge.py']
    def git(*args):
        return subprocess.check_output(['git',*args],cwd=root,text=True).strip()
    sha=git('log','-1','--format=%H','--',*paths)
    if not sha or any(git('rev-parse',f'{sha}:{p}')!=git('hash-object',p) for p in paths):
        raise RuntimeError('commit numerical sources before recording output')
    return sha


def run(output, digits, inverse_steps):
    sha=source_commit()
    manifest=output.with_suffix('.done')
    if output==manifest:
        raise ValueError('output extension must differ from .done')
    output.parent.mkdir(exist_ok=True,parents=True)
    with output.open('a+b') as out:
        fcntl.flock(out,fcntl.LOCK_EX)
        keys=set()
        out.seek(0)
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
                raise ValueError('output source mismatch or duplicate cell')
            keys.add(row['cell'])
        write_manifest(manifest,keys)
        for model in MODELS:
            for n in inverse_steps:
                for prec in digits:
                    key=f'{model}/{n}/{prec}'
                    if key in keys:
                        continue
                    row=calculate(model,n,prec)
                    row.update(cell=key,source_commit=sha)
                    out.write((json.dumps(row,separators=(',',':'))+'\n').encode())
                    out.flush()
                    os.fsync(out.fileno())
                    keys.add(key)
                    write_manifest(manifest,keys)
                    print(key,row.get('fitted_slope','control'),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=Path(__file__).with_suffix('.jsonl'))
    parser.add_argument('--digits',type=int,nargs='+',default=[50,75])
    parser.add_argument('--inverse-steps',type=int,nargs='+',default=[10000,100000])
    opts=parser.parse_args()
    if any(n<40 or n%40 for n in opts.inverse_steps):
        parser.error('inverse step counts must be positive multiples of 40 for even sampling')
    run(opts.output,opts.digits,opts.inverse_steps)
