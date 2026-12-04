"""Instantaneous frozen-orbit action on the round-one GD trajectories (Python 3)."""

import csv
from decimal import Decimal as D, localcontext
from functools import lru_cache
from pathlib import Path

ZERO, ONE, TWO = map(D, (0, 1, 2))
OUT = Path(__file__).with_suffix(".csv")


def pi():
    # Gauss-Legendre iteration doubles the number of correct digits.
    a, b, t, p = ONE, ONE / TWO.sqrt(), ONE / 4, ONE
    for _ in range(9):
        old_a = a
        a, b = (a + b) / 2, (a * b).sqrt()
        t -= p * (a - old_a) ** 2
        p *= 2
    return (a + b) ** 2 / (4 * t)


def potential(v):
    return ((2*v).exp() - 1)/2 - v


def turning_point(level, side, digits):
    inside, outside = ZERO, D(side)
    while potential(outside) < level:
        outside *= 2
    for _ in range(4 * digits):
        middle = (inside + outside)/2
        if middle == inside or middle == outside:
            break
        if potential(middle) < level:
            inside = middle
        else:
            outside = middle
    return (inside + outside)/2


@lru_cache(maxsize=None)
def trig_grid(n, digits):
    # The cache key includes precision. n is a power of two.
    cos_h, sin_h = -ONE, ZERO
    n_cells = 1
    while n_cells < n:
        cos_h, sin_h = ((1+cos_h)/2).sqrt(), ((1-cos_h)/2).sqrt()
        n_cells *= 2
    c, s = ONE, ZERO
    nodes = []
    for _ in range(1, n):
        c, s = c*cos_h - s*sin_h, s*cos_h + c*sin_h
        nodes.append((c, s))
    return nodes


def integrate(action_args, digits):
    """Compare nested cosine quadratures and physical-coordinate area bounds."""
    q, u, b, d = action_args
    v = (q*d/(2*b)).ln()/2
    level = u*u/(2*b) + potential(v)
    if level == 0:
        return (ZERO,) * 7
    left, right = (turning_point(level, sign, digits) for sign in (-1, 1))
    mid, half = (left+right)/2, (right-left)/2

    def momentum(v):
        return (2*b*max(ZERO, level-potential(v))).sqrt()

    def cosine_rule(n):
        # d(v)=half*sin(theta)*d(theta); the 1/pi cancels the theta-grid pi.
        return half * sum(s * momentum(mid - half*c)
                          for c, s in trig_grid(n, digits)) / n

    coarse = cosine_rule(32)
    result = cosine_rule(64)
    fine = cosine_rule(128)
    # Momentum is concave between the turning points. Chords underestimate
    # area, while each cell's midpoint rectangle overestimates it.
    n = 256
    h = (right-left)/n
    lo = h*sum(momentum(left+j*h) for j in range(1, n))/pi()
    hi = h*sum(momentum(left+(D(j)+D("0.5"))*h) for j in range(n))/pi()
    if not lo < fine < hi:
        raise ArithmeticError("independent enclosure failed")
    return fine, abs(result-coarse), abs(fine-result), lo, hi, left, right


def trajectory(model, inv_eps, q0, digits):
    with localcontext() as ctx:
        ctx.prec = digits
        eps = ONE / inv_eps
        quartic = ONE/64 if model == "sliding_quartic" else ZERO
        delta = eps.sqrt()
        x, r, z = (eps*q0).sqrt(), ZERO, ZERO
        for k in range(inv_eps+1):
            if k % (inv_eps//10) == 0:
                q = D(q0) if k == 0 else x*x/eps
                u = r/delta
                b = 1+z
                f = u*u/2 + q/4 - b*(q/2).ln()/2
                area = integrate((q, u, b, ONE), digits)
                # Cross-check using s(r)-2 in the momentum and c,d at GD's r.
                sr = 1+2*r
                local_b = sr*b if model != "confinement" else sr*sr
                off_surface = integrate((q, (r+r*r)/delta, local_b, sr*sr), digits)[0]
                yield (k, eps*k, q, u, b, f, *area, off_surface)
            if k == inv_eps:
                break
            sq = x*x/2
            next_x = -(1+r+r*r)*x
            if quartic:
                next_x -= 4 * quartic * x**3
            if model != "confinement":
                r, z = r + eps*(1+z) - (1+2*r)*sq, z + eps*(1+r)
            else:
                r += (1+2*r)*(eps-sq)
            x = next_x


def energy_at_fixed_action(target_action, b):
    """Invert the area by a secant iteration at the input b (energy above minimum)."""
    with localcontext() as ctx:
        ctx.prec = 40
        f_min = b * (1-b.ln()) / 2
        if target_action == 0:
            return f_min

        def residual(e):
            # The particular state at the potential minimum gives exactly the
            # same level set as a turning point; u^2/2 sets its excess energy.
            return integrate((2*b, (2*e).sqrt(), b, ONE), ctx.prec)[0] - target_action

        a, c = ZERO, target_action * (2*b).sqrt()
        fa = -target_action
        for _ in range(12):
            fc = residual(c)
            if abs(fc) < D("1e-30"):
                return f_min + c
            a, fa, c = c, fc, c - fc*(c-a)/(fc-fa)
        raise ArithmeticError("fixed-action inversion failed")


def run():
    header = ("model", "inv_eps", "q0", "k", "t", "q", "u", "b", "F", "I",
              "abs_I64_minus_I32", "abs_I128_minus_I64", "chord_lower",
              "midpoint_upper", "left_centered", "right_centered", "I_at_GD_coeff",
              "abs_I_precision_difference")
    with OUT.open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(header)
        for model in ("sliding", "confinement", "sliding_quartic"):
            for inv_eps in (10000, 100000, 1000000):
                for q0 in ((1, 2, 3) if model == "sliding" else (1,)):
                    # Do not interleave the generator contexts (Decimal is
                    # context-local). Repeat the whole GD orbit at each precision.
                    low = list(trajectory(model, inv_eps, q0, 55))
                    high = list(trajectory(model, inv_eps, q0, 85))
                    if model == "sliding" and inv_eps == 1000000 and q0 == 1:
                        for sample in high[-2:]:
                            reference = energy_at_fixed_action(high[0][6], sample[4])
                            print("t", sample[1], "F at initial action", format(reference, ".18g"),
                                  "observed F minus reference", format(sample[5]-reference, ".12g"))
                    for a, b in zip(low, high):
                        item = (*b, abs(b[6]-a[6]))
                        writer.writerow([model, inv_eps, q0, item[0],
                                         *(format(v, ".18g") for v in item[1:])])


if __name__ == "__main__":
    run()
