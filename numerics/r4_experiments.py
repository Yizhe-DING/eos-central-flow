"""Run from any directory: python3 numerics/r4_experiments.py (requires C++17 and GMP)."""

import argparse
import csv
import os
import subprocess
import tempfile
from collections import defaultdict
from decimal import Decimal as D, getcontext
from pathlib import Path

from r3_action import integrate

HERE = Path(__file__).resolve().parent
ZERO = D(0)
ONE = D(1)
getcontext().prec = 72


def make_paths(tmp):
    prefix = os.environ.get("GMP_PREFIX", "/opt/homebrew/opt/gmp")
    exe = tmp / "orbits"
    command = [os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
               "-isystem", str(Path(prefix) / "include"), "-L" + str(Path(prefix) / "lib"),
               str(HERE / "r4_orbits.cpp"), "-lgmpxx", "-lgmp", "-o", str(exe)]
    subprocess.run(command, check=True)
    for bits, mode in ((192, "det"), (256, "det"), (192, "noise")):
        path = tmp / (f"eos-r4-det{bits}.csv" if mode == "det" else "eos-r4-noise.csv")
        with path.open("w") as stream:
            subprocess.run([exe, str(bits), mode], stdout=stream, check=True)


def read(path):
    with path.open() as stream:
        return {(row[0], *map(int, row[1:5])): tuple(map(D, row[5:])) for row in csv.reader(stream)}


def slope(points):
    xs, ys = zip(*points)
    cx, cy = sum(xs)/len(xs), sum(ys)/len(ys)
    return sum((x-cx)*(y-cy) for x, y in points)/sum((x-cx)**2 for x in xs)


def quantile(xs, p):
    ys = sorted(xs)
    index = p*(len(ys)-1)
    j = int(index)
    return ys[j] + (index-j)*(ys[min(j+1,len(ys)-1)]-ys[j])


def sd(xs):
    m = sum(xs)/len(xs)
    return (sum((x-m)**2 for x in xs)/(len(xs)-1)).sqrt()


def k_integral(t, model):
    q, psi = [(0,0), (1,0), (D(1)/2,D(1)/64)][model]
    return (-2+32*psi-q)*t + 3*t*t/2 + t**3/3 + (5-32*psi)*(1+t/2).ln()


def barrier(c, step):
    # Regularized independent time: dt/dtau = s(2-s). Track both time integrals.
    def rhs(state):
        r,z,_,_,_ = state
        sharp=2+r+r*r
        rate=sharp*(2-sharp)
        return (rate*(1+z)-c*c*(1+2*r)/2, rate*(1+r), rate, r*rate, z*rate)

    def advance(state,h):
        def stage(d):
            return rhs([a+h*b/2 for a,b in zip(state,d)])
        k1=rhs(state)
        k2=stage(k1)
        k3=stage(k2)
        k4=rhs([a+h*b for a,b in zip(state,k3)])
        return [a+h*(b+2*d+2*e+f)/6 for a,b,d,e,f in zip(state,k1,k2,k3,k4)]

    state=[ZERO]*5
    initial=None
    for target in [D(".4"),D(".6")]:
        while True:
            nxt=advance(state,step)
            if nxt[2] >= target:
                lo,hi=ZERO,step
                for _ in range(100):
                    h=(lo+hi)/2
                    if advance(state,h)[2]<target:
                        lo=h
                    else:
                        hi=h
                state=advance(state,(lo+hi)/2)
                break
            state=nxt
        if initial is None:
            initial=state[3:]
    return tuple((v-v0)/D(".2") for v,v0 in zip(state[3:],initial))


def static_balance(c,z):
    lo,hi=-D(".49"),ZERO
    for _ in range(180):
        r=(lo+hi)/2
        if r+r*r+c*c*(1+2*r)/(4*(1+z)) < 0:
            lo=r
        else:
            hi=r
    return (lo+hi)/2


def report(tmp):
    low=read(tmp/"eos-r4-det192.csv")
    high=read(tmp/"eos-r4-det256.csv")
    if high.keys()!=low.keys():
        raise ValueError("precision changed a grid or a first-exit index")
    noise=read(tmp/"eos-r4-noise.csv")
    data=high|noise
    digits=getcontext().prec
    groups=defaultdict(list)
    rows=[]
    for key,vals in data.items():
        section,model,inv,seed,k=key
        if section not in ("S1","S2","S3","S5a","GRID"):
            continue
        action,_,diff,lo,hi,_,_=integrate(vals,digits)
        rows.append((key,action,diff,hi-lo,(hi-lo)/action))
        groups[section,model,inv].append((D(k)/inv,action,seed))
    rawerr=max(abs(a-b) for key in high if key[0]!="S4" for a,b in zip(high[key],low[key]))
    i0=groups["S1",0,10000][0][1]
    out=[]
    add=out.append
    def table(headers, data):
        add("| "+" | ".join(headers)+" |")
        add("|"+"|".join(["---"]*len(headers))+"|")
        for r in data: add("| "+" | ".join(map(str,r))+" |")
        add("")
    add("# R4 numerical checks")
    add("")
    add("All measurements come from GD with step size one and exact integer observation indices. The initial conditions are $x_0=\\sqrt{\\varepsilon}$ and zero valley coordinates. All decimals in the model inputs are exact rationals. Run `python3 numerics/r4_experiments.py` with C++17 and GMP. Set `GMP_PREFIX` for installations outside the default Homebrew prefix.")
    add("")
    add(f"Deterministic trajectories were run at 192 and 256 bits using GMP mpf. All seven first-exit indices agree across precisions. The largest absolute change in any recorded deterministic phase input outside the exit experiment is {rawerr:.2E}. Noisy trajectories and Gaussian generation used 192 bits (GMP MT seeds 0 through $n-1$, independent initialization per path, same seed set reused across parameter cells). The ratio-of-uniforms sampler compares $v^2$ to $-4u^2\\log u$ using a convergent series at working precision. These are finite samples.")
    add("")
    add(f"Action integration used {digits} decimal digits with turning-point bisection and cosine substitution via the R3 integrator. Across {len(rows)} samples the largest absolute difference between nested 64- and 128-panel rules is {max(r[2] for r in rows):.2E}. An independent concavity check bounded every answer between the chord and midpoint sums on 256 uniform physical-coordinate cells. The largest enclosure width is {max(r[3] for r in rows):.2E} (largest relative width {max(r[4] for r in rows):.2E}). These comparisons exclude interval certification of floating-point rounding. The computed initial action is {i0:.14f}.")
    add("")
    add(r"Sections 1--3 reproduce the referee's off-sheet observation convention. They use $u=(s(r,z)-2)/\sqrt{\varepsilon}$, $b=-\nabla s(r,z)\cdot\nabla h(r,z)$ and $d=|\nabla s(r,z)|^2$. The full A3 theorem uses the same $u$ with coefficients on the sheet above the current $z$, namely $b=-s_r(0,z)h_r(0,z)$ and $d=s_r(0,z)^2$. On bounded scaled-phase sets the coefficient differences are $O(\sqrt{\varepsilon})$. Section 5a records its separate $r/\sqrt{\varepsilon}$ convention below.")
    add("")
    add("## 1. Scalar models")
    add("")
    add("Each slope uses eleven samples at $t=j/20$, $0\\le j\\le10$. Write $s=2+y+ay^2/2$, $h'=-1+my$.")
    add("")
    coeffs=[("0, 0, 0, 0","2"),("2, −2, 0, 0","2"),("1, 0, 0, 0","1"),("0, −1, 0, 0","3"),("2, 0, 0, 1/64","0.25"),("2, 0, 1/8, 0","−0.5625"),("2, 0, 1/8, 1/64","−0.3125"),("2, 0, 1/10, 1/20","0.44")]
    table(["$(a,m,\\varphi,\\psi)$","predicted $\\kappa$","$10^{-4}$","$10^{-5}$","$10^{-6}$"],
          [(co,val,*[f"{slope([(t,I.ln()) for t,I,_ in groups['S1',j,inv]]):.6f}"
                     for inv in (10000,100000,1000000)]) for j,(co,val) in enumerate(coeffs)])
    legacy=slope([(t,I.ln()) for t,I,_ in groups["GRID",7,100000]])
    add(f"The eighth model at $10^{{-5}}$ gives {legacy:.6f} if sampled at the referee's indices $k=4999j$, $0\\le j\\le10$. The float64 expression `int(0.5/1e-5)` gave 49999 and the script then used integer division by 10. Our exact grid uses $k=5000j$, giving 0.441750. Both fits here use the same arbitrary-precision trajectory and quadrature.")
    add("")
    add("## 2. Tangential motion")
    add("")
    add("Here $s=2+(1+z/2)r+r^2$ and $h=-z-(1+z)r+qr^2/2$. Columns give the measured endpoint log ratio and the largest discrepancy over the 21 observation times $t=j/20$. The reference integral uses the analytic antiderivative. A sampled maximum can underestimate the full supremum.")
    add("")
    vals=[]
    for j,(q,psi) in enumerate([("0","0"),("1","0"),("1/2","1/64")]):
        line=[q,psi,f"{k_integral(ONE,j):.7f}"]
        for inv in (10000,100000,1000000):
            diff=[((I/i0).ln(),k_integral(t,j)) for t,I,_ in groups["S2",j,inv]]
            line.append(f"{diff[-1][0]:.7f} / {max(abs(a-b) for a,b in diff):.7f}")
        vals.append(line)
    table(["$q$","$\\psi$","$\\int_0^1\\kappa$","$10^{-4}$","$10^{-5}$","$10^{-6}$"],vals)
    add("## 3. Attractive two-cycle witness")
    add("")
    add("For $a=3$, $h=-y$, the proposed rate is $-1$. The last amplitude column is measured after precisely $5/\\varepsilon$ steps. The extra iterate used for the referee script's final amplitude appears separately.")
    add("")
    vals=[]
    for inv in (10000,100000,1000000):
        vals.append([str(ONE/inv),*[f"{I:.8f}" for t,I,_ in groups["S3",8,inv] if t>0],
                     f"{high['S3',8,inv,0,5*inv][0]:.7f}",f"{high['AFTER',8,inv,0,5*inv+1][0]:.7f}"])
    vals.append(["$I_0 e^{-t}$",*[f"{i0*D(-j).exp():.8f}" for j in range(1,6)],"",""])
    table(["$\\varepsilon$",*[f"$t={j}$" for j in range(1,6)],"$x_{5/\\varepsilon}^2/\\varepsilon$","one step later"],vals)
    add("## 4. First breakdown time")
    add("")
    add("The product update $q^+=(1+y+y^2)^2q$ retains the full exponent of GMP mpf. There is no cutoff of the transverse amplitude. Each hit has $|y_{k-1}|\\le1/4<|y_k|$.")
    add("")
    series=[]
    vals=[]
    for (sec,num,den,_,k),v in high.items():
        if sec!="S4":continue
        eps=D(num)/den
        assert abs(v[2])<=D(".25")<abs(v[0])
        t=eps*k
        vals.append([str(eps),str(k),str(t),f"{v[2]:+.8f}",f"{v[0]:+.8f}"])
        series.append((-eps.ln(),t))
    table(["$\\varepsilon$","first $k$","$k\\varepsilon$","previous $y$","exit $y$"],vals)
    add(f"The least-squares slope against $\\log(1/\\varepsilon)$ is {slope(series[:-1]):.6f} for the original six grids and {slope(series):.6f} including $10^{{-6}}$. The target coefficient is 0.75. Finite fits cannot establish this asymptotic coefficient.")
    add("")
    add("## 5. Stochastic sliding")
    add("")
    add("For $\\nu=\\varepsilon^p$, the error is the path maximum of $|r_k|+|z_k-k\\varepsilon|$. The table gives its sample median and the terminal action defined by the referee's surface convention $u=r/\\sqrt{\\varepsilon}, b=1+z, d=1$. The quartiles interpolate adjacent order statistics.")
    add("")
    vals=[]
    for j,p in enumerate(["3/4","5/4"]):
        for inv in (10000,100000,1000000,2000000):
            subset=groups["S5a",j,inv]
            II=[I for _,I,_ in subset]
            err=[noise["ERR",j,inv,seed,inv][0] for _,_,seed in subset]
            med=quantile(err,D(".5"))
            vals.append([p,str(ONE/inv),len(subset),f"{med:.8f}",f"{med*D(inv).sqrt():.4f}",f"{quantile(II,D('.5')):.7f}",f"{(quantile(II,D('.75'))-quantile(II,D('.25')))/i0:.4f}"])
    table(["$p$","$\\varepsilon$","paths","median error","median error / $\\sqrt{\\varepsilon}$","median $I(1)$","IQR / $I_0$"],vals)
    add("For $\\nu=c\\sqrt{\\varepsilon}$, the frozen subcritical recursion in $x/\\sqrt{\\varepsilon}$ is a discrete AR(1) with multiplier $1-s$. Its stationary second moment solves $m=(1-s)^2m+c^2$ for $0<s<2$. Substitution gives $r'=1+z-c^2(1+2r)/(2s(2-s))$, $z'=1+r$, $s=2+r+r^2$. The numerical barrier reference starts at $r=z=t=0$ and solves the regularized system in time $\\tau$, $dt/d\\tau=s(2-s)$. Integrating $r\\,dt$ over $[0.4,0.6]$ retains the transient response. The final column is the referee's instantaneous leading-order balance evaluated at the observed mean $z$.")
    add("")
    vals=[]
    for j,c in enumerate(map(D,[".3",".6","1"]),2):
        coarse=barrier(c,D(".02"))
        fine=barrier(c,D(".01"))
        for inv in (10000,100000,1000000):
            obs=[noise["S5b",j,inv,seed,3*inv//5] for seed in range(6)]
            rr=[v[0] for v in obs]
            z=sum(v[1] for v in obs)/len(obs)
            vals.append([str(c),str(ONE/inv),f"{sum(rr)/len(rr):+.7f}",f"{sd(rr)/D(len(obs)).sqrt():.6f}",
                         f"{fine[0]:+.7f}",f"{abs(fine[0]-coarse[0]):.2E}",f"{static_balance(c,z):+.7f}"])
    table(["$c$","$\\varepsilon$","mean $r$, six paths","sample SE","barrier ODE mean","RK4 refinement difference","static balance"],vals)
    add("The ODE refinement difference measures time discretization; the sample standard error describes only the spread of six path averages. No probability limit or infinite-time capture statement follows from these experiments.")
    (HERE/"r4_results.md").write_text("\n".join(out)+"\n")
    with (HERE/"r4_samples.csv").open("w",newline="") as stream:
        writer=csv.writer(stream)
        writer.writerow(["section","model","denominator","seed","step","q_scaled_or_rmean","u_or_zmean","b_or_prev_y","d","action","I128_minus_I64_abs","quadrature_enclosure_width"])
        actions={r[0]:r[1:4] for r in rows}
        for key in sorted(data):
            values=data[key]
            writer.writerow([*key,*(format(v,".19g") for v in values),*(format(v,".19g") for v in actions.get(key,()))])


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--from-paths",type=Path,help="reuse raw GMP output from a previous run")
    args=parser.parse_args()
    if args.from_paths:
        report(args.from_paths)
    else:
        with tempfile.TemporaryDirectory() as name:
            tmp=Path(name)
            make_paths(tmp)
            report(tmp)
