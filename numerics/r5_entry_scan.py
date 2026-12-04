"""R5-01 entry-depth scan for affine obstructions and the M1 combined loss.

Each cell covers all k=0,...,1/eps. The invariant branch is evaluated as a
rational closed form. Run python3 numerics/r5_entry_scan.py after committing.
"""

import argparse
from decimal import Decimal as D, localcontext
import fcntl
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess

from r5_bridge import write_manifest
from r5_general import check_gradient, gradient, models

ZERO, ONE, TWO = map(D,(0,1,2))
THETAS = ('0.5','1','1.25','1.4','1.5')


def quantities(n, theta):
    eps=ONE/n
    E=theta*D(n).ln()
    seed=eps**(theta+ONE/2)
    scale=(eps*(1+E)).sqrt()
    return eps,E,seed,scale


def affine(n, theta):
    eps,E,seed,scale=quantities(n,theta)
    # z is distance with sign from the *exact* invariant branch. This change
    # of coordinates eliminates the cancellation in the unstable multiplier.
    shifted=eps/(1+eps)
    z=-(eps**3)/(1+eps) if theta==D('1.5') else eps*shifted-seed
    z0=z
    y=ZERO
    yinc=eps+eps*shifted/2
    half=(1+eps)/2
    peak_y=ZERO
    peak_sq,k_y,k_all=(shifted+z)**2,0,0
    for k in range(1,n+1):
        z,y=(1-(2+y)*(1+eps))*z, y+yinc-half*z*z
        if abs(y)>peak_y:
            peak_y,k_y=abs(y),k
        squared=(shifted+z)**2+y*y
        if squared>peak_sq:
            peak_sq,k_all=squared,k
    return {'E':str(E),'xbar':str(eps),'x0':str(eps-seed),'seed_magnitude':str(seed),
            'signed_seed_from_exact_branch':str(z0),'k_y':k_y,'k_all':k_all,
            'max_valley':str(peak_y),'max_valley_ratio':str(peak_y/scale),
            'max_ambient':str(peak_sq.sqrt()),'max_ambient_ratio':str(peak_sq.sqrt()/scale),
            'end_state':[str(shifted+z),str(y)]}


def rational_decimal(value):
    return D(value.numerator)/D(value.denominator)


def exact_branch(n):
    eps=Fraction(1,n)
    x=eps/(1+eps)
    # y increases by the same positive rational at every step; the exact
    # maximum (and the exact ambient maximum) is attained at the end.
    yinc=eps+eps*x/2
    y=n*yinc
    d_eps=rational_decimal(eps)
    E=D('1.5')*D(n).ln()+(1+d_eps).ln()
    scale=(d_eps*(1+E)).sqrt()
    ambient=rational_decimal(y*y+x*x).sqrt()
    return {'E':str(E),'seed_depth_formula':'(3/2)log(1/eps)+log(1+eps)',
            'x0_rational':str(x),'seed_magnitude_rational':str(eps-x),
            'signed_seed_from_exact_branch':'0','y_increment_rational':str(yinc),
            'k_y':n,'k_all':n,'max_valley_rational':str(y),'max_valley':str(rational_decimal(y)),
            'max_valley_ratio':str(rational_decimal(y)/scale),'max_ambient':str(ambient),
            'max_ambient_ratio':str(ambient/scale),'end_state':[str(x),str(y)]}


def center_from_exponentials(ex,ez,radius):
    # sech(t) = 2 exp(t)/(1+exp(2t)); tanh(t) = (exp(2t)-1)/(exp(2t)+1).
    xx,zz=ex*ex,ez*ez
    return (2*radius*ex/(1+xx),radius*(xx-1)/(xx+1),ZERO,ZERO,
            2*ez/(1+zz),(zz-1)/(zz+1))


def combined(n, theta, digits):
    eps,E,seed,scale=quantities(n,theta)
    m=models()['combined']
    check_gradient(m,digits)
    xbar=-eps*m.b/2
    active=xbar-seed
    state=(m.radius+m.d*active,ZERO,m.c*active,ZERO,ONE,ZERO)
    initial=state
    ex,ez=ONE,ONE
    tick_x,tick_z=(eps*m.omega).exp(),(eps*m.f).exp()
    peak_all,peak_valley=-ONE,-ONE
    peak_rows={}
    for k in range(n+1):
        # Evaluating the exact central curve, not stepping a numerical ODE.
        # Reset products every 256 steps to suppress accumulated roundoff.
        if k%256==0:
            ex=(k*eps*m.omega).exp()
            ez=(k*eps*m.f).exp()
        center=center_from_exponentials(ex,ez,m.radius)
        x,y,p,q,u,v=state
        cx,cy,_,_,cu,cv=center
        base_sq=(u-cu)**2+(v-cv)**2
        ambient=base_sq+(x-cx)**2+(y-cy)**2+p*p+q*q
        r=(x*x+y*y).sqrt()
        vx,vy=m.radius*x/r,m.radius*y/r
        valley=base_sq+(vx-cx)**2+(vy-cy)**2
        if ambient>peak_all:
            peak_all=ambient
            peak_rows['ambient']=(k,state,center)
        if valley>peak_valley:
            peak_valley=valley
            peak_rows['valley']=(k,(vx,vy,ZERO,ZERO,u,v),center)
        if k<n:
            gs=gradient(m,state,eps)
            state=tuple(x-z for x,z in zip(state,gs))
            ex,ez=ex*tick_x,ez*tick_z
    out={'E':str(E),'xbar':str(xbar),'x0_active':str(active),'w0':['0','0'],
         'seed_magnitude':str(seed),'initial_state':list(map(str,initial)),
         'end_state':list(map(str,state)), 'end_center':list(map(str,center))}
    for name,value in [('ambient',peak_all),('valley',peak_valley)]:
        step,pref,ref=peak_rows[name]
        out.update({f'max_{name}':str(value.sqrt()),f'max_{name}_ratio':str(value.sqrt()/scale),
                    f'k_{name}':step,f'{name}_peak_position':list(map(str,pref)),
                    f'{name}_center_at_peak':list(map(str,ref))})
    return out


def calculate(model,theta,n,digits):
    with localcontext() as ctx:
        ctx.prec=digits
        if model=='affine_exact_branch':
            return exact_branch(n)
        if model=='affine':
            return affine(n,D(theta))
        return combined(n,D(theta),digits)


def revision():
    root=Path(__file__).resolve().parents[1]
    paths=['numerics/r5_entry_scan.py','numerics/r5_general.py','numerics/r5_bridge.py','numerics/r3_action.py']
    def git(*args):
        return subprocess.check_output(['git',*args],cwd=root,text=True).strip()
    sha=git('log','-1','--format=%H','--',*paths)
    if not sha or any(git('rev-parse',f'{sha}:{p}')!=git('hash-object',p) for p in paths):
        raise RuntimeError('commit numerical sources before recording output')
    return sha


def run(output,inverse_steps,digits,selected):
    sha=revision()
    manifest=output.with_suffix('.done')
    if output==manifest:
        raise ValueError('output extension must differ from .done')
    output.parent.mkdir(exist_ok=True,parents=True)
    with output.open('a+b') as out:
        fcntl.flock(out,fcntl.LOCK_EX)
        keys=set()
        out.seek(0)
        while True:
            offset=out.tell()
            line=out.readline()
            if not line:
                break
            if not line.endswith(b'\n'):
                out.truncate(offset)
                break
            row=json.loads(line)
            if row['source_commit']!=sha or row['cell'] in keys:
                raise ValueError('output source mismatch or duplicate cell')
            keys.add(row['cell'])
        write_manifest(manifest,keys)
        for n in inverse_steps:
            for model in selected:
                angles=('exact',) if model=='affine_exact_branch' else THETAS
                for theta in angles:
                    for prec in digits:
                        key=f'{model}/{n}/{theta}/{prec}'
                        if key in keys:
                            continue
                        row=calculate(model,theta,n,prec)
                        row.update(cell=key,model=model,theta=theta,digits=prec,inv_epsilon=n,
                                   horizon='1',seed='deterministic negative displacement',source_commit=sha)
                        out.write((json.dumps(row,separators=(',',':'))+'\n').encode())
                        out.flush()
                        os.fsync(out.fileno())
                        keys.add(key)
                        write_manifest(manifest,keys)
                        print(key,row['max_valley_ratio'][:15],row['max_ambient_ratio'][:15],flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=Path(__file__).with_suffix('.jsonl'))
    parser.add_argument('--inverse-steps',type=int,nargs='+',default=[1000,10000,100000,1000000])
    parser.add_argument('--digits',type=int,nargs='+',default=[50,75])
    parser.add_argument('--models',choices=['affine','affine_exact_branch','combined'],nargs='+',
                        default=['affine','affine_exact_branch','combined'])
    args=parser.parse_args()
    if min(args.inverse_steps)<1 or min(args.digits)<1:
        parser.error('step count and precision must be positive')
    run(args.output,args.inverse_steps,args.digits,args.models)
