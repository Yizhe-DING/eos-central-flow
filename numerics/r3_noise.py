"""Simulate first-round GD with stepwise additive transverse Gaussian noise.

From the project root: python3 numerics/r3_noise.py > numerics/r3_noise.csv
Only the Python standard library is needed. No binary floats are used.
"""
import argparse
import csv
from decimal import Decimal as D, localcontext
import random
import sys


def gaussians(seed):
    """Marsaglia polar pairs, driven by midpoints of 512-bit uniform cells."""
    rng = random.Random(seed)
    denominator = D(1 << 512)

    def signed_uniform():
        return D(2 * rng.getrandbits(512) + 1 - (1 << 512)) / denominator

    while True:
        u, v = signed_uniform(), signed_uniform()
        r = u*u + v*v
        if not 0 < r < 1:
            continue
        scale = (-2*r.ln()/r).sqrt()
        yield u*scale
        yield v*scale


class Path:
    def __init__(self, eps, sigma, den):
        self.x, self.y = eps.sqrt()/8, -D(1)/4
        self.eps, self.sigma, self.den = eps, sigma, den
        self.cross = self.cross_x = self.recover = self.pre_error = None
        self.peak = self.y
        self.max_error = self.late_abs = D(0)

    def observe(self, k):
        t = self.eps*k
        reference = min(t - D(1)/4, D(0))
        self.peak = max(self.peak, self.y)
        self.max_error = max(self.max_error, abs(reference - self.y))
        if k == self.den // 16:
            self.pre_error = reference - self.y
        if 2*k > 3*self.den:
            self.late_abs = max(self.late_abs, abs(self.y))
        if self.cross is None and self.y >= 0:
            self.cross, self.cross_x = k, abs(self.x)
        if self.cross is not None and self.recover is None and self.x*self.x >= self.eps/4:
            self.recover = k

    def step(self, normal):
        x, y = self.x, self.y
        self.x = -(1 + y + y*y)*x + self.sigma*normal
        self.y = y + self.eps - (1 + 2*y)*x*x/2


def run(den, seed):
    eps = 1/D(den)
    modes = [("none", D(0)), ("1e-8", D("1e-8")), ("sqrt_eps", eps.sqrt())]
    paths = [Path(eps, sigma, den) for _, sigma in modes]
    prefix_energy = D(0)
    draws = gaussians(seed)
    for k in range(2*den+1):
        for path in paths:
            path.observe(k)
        if k == 2*den:
            break
        normal = next(draws)
        if k < den//16:
            prefix_energy += normal*normal
        for path in paths:
            path.step(normal)
    for (mode, _), path in zip(modes, paths):
        delay = None if path.recover is None else eps*(path.recover - path.cross)
        yield [den, seed, mode, prefix_energy/(den//16), path.pre_error, path.cross,
               path.cross_x, path.recover, delay, path.peak, path.late_abs, path.max_error]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--digits", type=int, default=80)
    args = parser.parse_args()
    with localcontext() as ctx:
        ctx.prec = args.digits
        ctx.Emin, ctx.Emax = -999999, 999999
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow("inv_eps seed noise early_mean_xi2 deficit_at_1_16 k_cross abs_x_cross "
                        "k_recover slow_recovery_delay max_y late_abs_y sup_y_error".split())
        for den in (6400, 64000):
            for seed in (0, 1):
                for row in run(den, seed):
                    writer.writerow(format(v, ".18g") if isinstance(v, D) else v for v in row)


if __name__ == "__main__":
    main()
