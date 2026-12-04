"""Reproduce the referee's delay experiment and compare cubic losses.

Run with Python 3 and NumPy. Decimal's exponent range is independent of
its significand precision. NumPy supplies only the original PCG64 draws.
"""
import argparse
import csv
from decimal import Decimal as D, localcontext
import sys
import numpy as np


def trajectory(den, model, noise_name, rng, initial):
    e = 1 / D(den)
    delta = e.sqrt()
    nu = {"none": D(0), "1e-8": D("1e-8"), "eps^1.5": e * delta}[noise_name]
    draws = iter(rng.standard_normal(2 * den)) if nu else None
    y, x = (-D(1) / 4, delta / 8) if initial == "stable" else (D(0), delta / 2)
    peak, late_abs, late_sum, late_count = y, D(0), D(0), 0
    pre_min = abs(x)
    crossing = None
    for k in range(2 * den):
        q = x * x / e
        if crossing is None:
            pre_min = min(pre_min, abs(x))
            if y >= 0:
                crossing = (k, abs(x), (delta / abs(x)).ln())
        peak = max(peak, y)
        if 2 * k > 3 * den:
            late_abs = max(late_abs, abs(y))
            late_sum += q
            late_count += 1
        if model == "delay":
            x, y = -(1 + y + y*y)*x, y + e - (1 + 2*y)*x*x/2
        elif model == "affine":
            x, y = -(1 + y)*x, y + e - x*x/2
        elif model == "cubic":
            # g=(2+y)x²/2+x³/4, h=-y
            x, y = -(1 + y + 3*x/4)*x, y + e - x*x/2
        else:
            # g=(2+y+y²)x²/2 + (1+y)x³/8 - x⁴/32
            x, y = (-(1+y+y*y+3*(1+y)*x/8-x*x/8)*x,
                    y + e - (1+2*y)*x*x/2 - x**3/8)
        if draws is not None:
            x += nu * D.from_float(float(next(draws)))
    k, seed, energy = crossing
    return (model, initial, den, noise_name, k, seed, pre_min, energy, e*energy,
            (2*e*energy).sqrt(), peak, late_abs, late_abs/delta, late_sum/late_count)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--digits", type=int, default=80)
    parser.add_argument("--gain", action="store_true", help="integrate the pre-crossing logarithmic gain")
    args = parser.parse_args()
    with localcontext() as ctx:
        ctx.prec = args.digits
        ctx.Emin, ctx.Emax = -999999, 999999
        if args.gain:
            for n in (256, 512, 1024):
                step = D(1) / (4*n)
                total = D(0)
                for k in range(n+1):
                    y = -D(1)/4+k*step
                    weight = 1 if k in (0, n) else (4 if k % 2 else 2)
                    total -= weight*(1+y+y*y).ln()
                print(n, format(total*step/3, ".14f"))
            return
        rng = np.random.default_rng(0)
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow("model start inv_eps noise k_gamma abs_x_gamma min_abs_through_gamma E eps_E predicted_peak max_y late_abs_y late_abs_y_scaled late_mean_q".split())
        for den in (6400, 64000):
            for noise in ("none", "1e-8", "eps^1.5"):
                row = trajectory(den, "delay", noise, rng, "stable")
                writer.writerow(format(v, ".12g") if isinstance(v, D) else v for v in row)
        for model in ("affine", "cubic", "variable_cubic"):
            for den in (6400, 64000):
                row = trajectory(den, model, "none", rng, "boundary")
                writer.writerow(format(v, ".12g") if isinstance(v, D) else v for v in row)


if __name__ == "__main__":
    main()
