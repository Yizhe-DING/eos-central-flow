# R4 numerical checks

All measurements come from GD with step size one and exact integer observation indices. The initial conditions are $x_0=\sqrt{\varepsilon}$ and zero valley coordinates. All decimals in the model inputs are exact rationals. Run `python3 numerics/r4_experiments.py` with C++17 and GMP. Set `GMP_PREFIX` for installations outside the default Homebrew prefix.

Deterministic trajectories were run at 192 and 256 bits using GMP mpf. All seven first-exit indices agree across precisions. The largest absolute change in any recorded deterministic phase input outside the exit experiment is 4.30E-52. Noisy trajectories and Gaussian generation used 192 bits (GMP MT seeds 0 through $n-1$, independent initialization per path, same seed set reused across parameter cells). The ratio-of-uniforms sampler compares $v^2$ to $-4u^2\log u$ using a convergent series at working precision. These are finite samples.

Action integration used 72 decimal digits with turning-point bisection and cosine substitution via the R3 integrator. Across 554 samples the largest absolute difference between nested 64- and 128-panel rules is 6.04E-52. An independent concavity check bounded every answer between the chord and midpoint sums on 256 uniform physical-coordinate cells. The largest enclosure width is 5.86E-3 (largest relative width 5.33E-4). These comparisons exclude interval certification of floating-point rounding. The computed initial action is 0.06883882653194.

Sections 1--3 reproduce the referee's off-sheet observation convention. They use $u=(s(r,z)-2)/\sqrt{\varepsilon}$, $b=-\nabla s(r,z)\cdot\nabla h(r,z)$ and $d=|\nabla s(r,z)|^2$. The full A3 theorem uses the same $u$ with coefficients on the sheet above the current $z$, namely $b=-s_r(0,z)h_r(0,z)$ and $d=s_r(0,z)^2$. On bounded scaled-phase sets the coefficient differences are $O(\sqrt{\varepsilon})$. Section 5a records its separate $r/\sqrt{\varepsilon}$ convention below.

## 1. Scalar models

Each slope uses eleven samples at $t=j/20$, $0\le j\le10$. Write $s=2+y+ay^2/2$, $h'=-1+my$.

| $(a,m,\varphi,\psi)$ | predicted $\kappa$ | $10^{-4}$ | $10^{-5}$ | $10^{-6}$ |
|---|---|---|---|---|
| 0, 0, 0, 0 | 2 | 2.022076 | 2.001198 | 2.001613 |
| 2, −2, 0, 0 | 2 | 2.001976 | 2.000148 | 2.000095 |
| 1, 0, 0, 0 | 1 | 1.006948 | 1.002604 | 0.999834 |
| 0, −1, 0, 0 | 3 | 3.038344 | 2.997628 | 3.000667 |
| 2, 0, 0, 1/64 | 0.25 | 0.260864 | 0.250643 | 0.250340 |
| 2, 0, 1/8, 0 | −0.5625 | -0.578025 | -0.565071 | -0.567264 |
| 2, 0, 1/8, 1/64 | −0.3125 | -0.319041 | -0.314814 | -0.317204 |
| 2, 0, 1/10, 1/20 | 0.44 | 0.464490 | 0.441750 | 0.434476 |

The eighth model at $10^{-5}$ gives 0.440879 if sampled at the referee's indices $k=4999j$, $0\le j\le10$. The float64 expression `int(0.5/1e-5)` gave 49999 and the script then used integer division by 10. Our exact grid uses $k=5000j$, giving 0.441750. Both fits here use the same arbitrary-precision trajectory and quadrature.

## 2. Tangential motion

Here $s=2+(1+z/2)r+r^2$ and $h=-z-(1+z)r+qr^2/2$. Columns give the measured endpoint log ratio and the largest discrepancy over the 21 observation times $t=j/20$. The reference integral uses the analytic antiderivative. A sampled maximum can underestimate the full supremum.

| $q$ | $\psi$ | $\int_0^1\kappa$ | $10^{-4}$ | $10^{-5}$ | $10^{-6}$ |
|---|---|---|---|---|---|
| 0 | 0 | 1.8606589 | 1.8606475 / 0.0116702 | 1.8621823 / 0.0032497 | 1.8606952 / 0.0012042 |
| 1 | 0 | 0.8606589 | 0.8661102 / 0.0153639 | 0.8607159 / 0.0045930 | 0.8599862 / 0.0015250 |
| 1/2 | 1/64 | 1.6579263 | 1.6529085 / 0.0082285 | 1.6553696 / 0.0026053 | 1.6580703 / 0.0007656 |

## 3. Attractive two-cycle witness

For $a=3$, $h=-y$, the proposed rate is $-1$. The last amplitude column is measured after precisely $5/\varepsilon$ steps. The extra iterate used for the referee script's final amplitude appears separately.

| $\varepsilon$ | $t=1$ | $t=2$ | $t=3$ | $t=4$ | $t=5$ | $x_{5/\varepsilon}^2/\varepsilon$ | one step later |
|---|---|---|---|---|---|---|---|
| 0.0001 | 0.02547996 | 0.00925398 | 0.00340420 | 0.00124975 | 0.00046039 | 1.9564543 | 1.9577422 |
| 0.00001 | 0.02539422 | 0.00935525 | 0.00343620 | 0.00125675 | 0.00046374 | 2.0006290 | 2.0001708 |
| 0.000001 | 0.02533376 | 0.00931321 | 0.00342923 | 0.00126108 | 0.00046413 | 1.9640434 | 1.9639104 |
| $I_0 e^{-t}$ | 0.02532439 | 0.00931632 | 0.00342728 | 0.00126083 | 0.00046383 |  |  |

## 4. First breakdown time

The product update $q^+=(1+y+y^2)^2q$ retains the full exponent of GMP mpf. There is no cutoff of the transverse amplitude. Each hit has $|y_{k-1}|\le1/4<|y_k|$.

| $\varepsilon$ | first $k$ | $k\varepsilon$ | previous $y$ | exit $y$ |
|---|---|---|---|---|
| 0.001 | 3452 | 3.452 | -0.24376909 | -0.25398497 |
| 0.0003 | 14670 | 4.4010 | +0.24956539 | +0.25001513 |
| 0.0001 | 53723 | 5.3723 | +0.24996522 | +0.25011521 |
| 0.00003 | 204347 | 6.13041 | +0.24998785 | +0.25003285 |
| 0.00001 | 676873 | 6.76873 | -0.24901326 | -0.25002291 |
| 0.000003 | 2562311 | 7.686933 | -0.24818992 | -0.25036018 |
| 0.000001 | 8876556 | 8.876556 | +0.24999999 | +0.25000149 |

The least-squares slope against $\log(1/\varepsilon)$ is 0.717802 for the original six grids and 0.751806 including $10^{-6}$. The target coefficient is 0.75. Finite fits cannot establish this asymptotic coefficient.

## 5. Stochastic sliding

For $\nu=\varepsilon^p$, the error is the path maximum of $|r_k|+|z_k-k\varepsilon|$. The table gives its sample median and the terminal action defined by the referee's surface convention $u=r/\sqrt{\varepsilon}, b=1+z, d=1$. The quartiles interpolate adjacent order statistics.

| $p$ | $\varepsilon$ | paths | median error | median error / $\sqrt{\varepsilon}$ | median $I(1)$ | IQR / $I_0$ |
|---|---|---|---|---|---|---|
| 3/4 | 0.0001 | 12 | 0.03551416 | 3.5514 | 0.9616947 | 19.2997 |
| 3/4 | 0.00001 | 12 | 0.01251863 | 3.9587 | 0.4755720 | 25.7615 |
| 3/4 | 0.000001 | 6 | 0.00459282 | 4.5928 | 0.2170580 | 11.0169 |
| 3/4 | 5E-7 | 6 | 0.00361859 | 5.1175 | 0.4756645 | 10.1018 |
| 5/4 | 0.0001 | 12 | 0.00518674 | 0.5187 | 0.0627684 | 0.1098 |
| 5/4 | 0.00001 | 12 | 0.00170366 | 0.5387 | 0.0722811 | 0.2897 |
| 5/4 | 0.000001 | 6 | 0.00052875 | 0.5288 | 0.0686110 | 0.0849 |
| 5/4 | 5E-7 | 6 | 0.00036649 | 0.5183 | 0.0668448 | 0.0801 |

For $\nu=c\sqrt{\varepsilon}$, the frozen subcritical recursion in $x/\sqrt{\varepsilon}$ is a discrete AR(1) with multiplier $1-s$. Its stationary second moment solves $m=(1-s)^2m+c^2$ for $0<s<2$. Substitution gives $r'=1+z-c^2(1+2r)/(2s(2-s))$, $z'=1+r$, $s=2+r+r^2$. The numerical barrier reference starts at $r=z=t=0$ and solves the regularized system in time $\tau$, $dt/d\tau=s(2-s)$. Integrating $r\,dt$ over $[0.4,0.6]$ retains the transient response. The final column is the referee's instantaneous leading-order balance evaluated at the observed mean $z$.

| $c$ | $\varepsilon$ | mean $r$, six paths | sample SE | barrier ODE mean | RK4 refinement difference | static balance |
|---|---|---|---|---|---|---|
| 0.3 | 0.0001 | -0.0151269 | 0.001070 | -0.0150948 | 1.49E-13 | -0.0148612 |
| 0.3 | 0.00001 | -0.0156212 | 0.000382 | -0.0150948 | 1.49E-13 | -0.0148616 |
| 0.3 | 0.000001 | -0.0153585 | 0.000168 | -0.0150948 | 1.49E-13 | -0.0148627 |
| 0.6 | 0.0001 | -0.0620928 | 0.002582 | -0.0608499 | 1.01E-11 | -0.0576154 |
| 0.6 | 0.00001 | -0.0615165 | 0.000535 | -0.0608499 | 1.01E-11 | -0.0576098 |
| 0.6 | 0.000001 | -0.0616081 | 0.000253 | -0.0608499 | 1.01E-11 | -0.0576174 |
| 1 | 0.0001 | -0.1642891 | 0.003767 | -0.1608871 | 7.99E-11 | -0.1457976 |
| 1 | 0.00001 | -0.1612179 | 0.000841 | -0.1608871 | 7.99E-11 | -0.1458009 |
| 1 | 0.000001 | -0.1618241 | 0.000390 | -0.1608871 | 7.99E-11 | -0.1458141 |

The ODE refinement difference measures time discretization; the sample standard error describes only the spread of six path averages. No probability limit or infinite-time capture statement follows from these experiments.
