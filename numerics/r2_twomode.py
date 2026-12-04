"""Numerical sections and finite-time stretch for the isotropic two-mode ODE.

Run with Python 3 and NumPy: python3 numerics/r2_twomode.py
All initial states are explicit. No random numbers are used. Coordinates for
the singular-value norm are (a,b,u,v,w), with v counted once. The conserved
size used in J counts v twice, as in the Lean theorem.
"""

import csv
from math import exp, log, sqrt
from pathlib import Path

import numpy as np


OUTPUT = Path(__file__).resolve().parent
INITIAL = {
    "rotation": (sqrt(2), sqrt(2), -1.0, 0.0, 1.0),
    "mixed": (1.3, -0.6, 0.2, 0.8, -0.3),
    "anisotropic": (-0.75, 1.8, 1.0, -0.45, 0.25),
}
HORIZONS = (16, 32, 64)


def vector_field(x):
    a, b, u, v, w = x
    return np.array([u*a + v*b, v*a + w*b, 2-a*a, -a*b, 2-b*b])


def augmented_field(state):
    x, tangent = state[:, 0], state[:, 1:]
    a, b, u, v, w = x
    jac = np.array([[u, v, a, b, 0], [v, w, 0, a, b], [-2*a, 0, 0, 0, 0],
                    [-b, -a, 0, 0, 0], [0, -2*b, 0, 0, 0]])
    return np.column_stack((vector_field(x), jac @ tangent))


def rk4(fun, x, dt):
    k1 = fun(x)
    k2 = fun(x + (dt/2)*k1)
    k3 = fun(x + (dt/2)*k2)
    k4 = fun(x + dt*k3)
    return x + (dt/6)*(k1 + 2*k2 + 2*k3 + k4)


def invariant(x):
    a, b, u, v, w = x
    area = a*(v*a+w*b) - b*(u*a+v*b)
    return area*exp(-(a*a+b*b+u*u+2*v*v+w*w)/4)


def section(x, dt):
    """Locate b=0 on an upcrossing by repeated partial RK4 steps from x."""
    lo, hi = 0.0, dt
    for _ in range(40):
        mid = (lo + hi)/2
        if rk4(vector_field, x, mid)[1] < 0:
            lo = mid
        else:
            hi = mid
    tau = (lo + hi)/2
    event = rk4(vector_field, x, tau)
    speed = vector_field(event)[1]
    if speed <= 0:
        raise ArithmeticError("section did not cross upwards")
    return tau, event, speed


def run(label, initial, subdivisions, stats, sections):
    dt = 1/subdivisions
    state = np.column_stack((initial, np.eye(5)))
    j0 = invariant(initial)
    max_drift = 0.0
    count = 0
    log_scale = 0.0
    for i in range(1, HORIZONS[-1]*subdivisions + 1):
        left = state[:, 0]
        state = rk4(augmented_field, state, dt)
        right = state[:, 0]
        max_drift = max(max_drift, abs(invariant(right) - j0))
        if left[1] < 0 <= right[1]:
            tau, event, speed = section(left, dt)
            count += 1
            sections.append((label, dt, count, (i-1)*dt + tau, *event, speed))
        if i % subdivisions == 0:
            # Scalar rescaling preserves all singular directions.
            scale = np.linalg.norm(state[:, 1:])
            log_scale += log(scale)
            state[:, 1:] /= scale
            horizon = i // subdivisions
            if horizon in HORIZONS:
                smax = np.linalg.svd(state[:, 1:], compute_uv=False)[0]
                ftle = (log(smax) + log_scale)/horizon
                stats.append((label, *initial, dt, horizon, count, j0, max_drift, ftle))


def write_csv(name, header, rows):
    with (OUTPUT/name).open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(header.split())
        for row in rows:
            writer.writerow(format(value, ".13g") if isinstance(value, float) else value
                            for value in row)


def main():
    stats, sections = [], []
    for label, initial in INITIAL.items():
        for subdivisions in (100, 200):
            run(label, initial, subdivisions, stats, sections)
    write_csv("r2_twomode.csv",
              "case a0 b0 u0 v0 w0 step time crossings invariant0 max_abs_drift max_ftle", stats)
    write_csv("r2_twomode_sections.csv",
              "case step index time a b u v w db_dt", sections)


if __name__ == "__main__":
    main()
