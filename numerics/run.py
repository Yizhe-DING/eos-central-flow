"""M2 experiments. Run from any directory with `python3 numerics/run.py`."""

import csv
from array import array
from math import ceil, cos, exp, hypot, log, log1p, sin, sqrt
from pathlib import Path
import random
import subprocess
import sys

OUT = Path(__file__).resolve().parent
SEED = 260903
POWERS = (8, 10, 12, 14, 16, 18)
OMEGA, SLOPE, SPEED, STABLE = 0.75, 0.4, 0.5, 0.6


def write_table(name, rows):
    with (OUT / name).open('w', newline='', encoding='utf-8') as file:
        writer = csv.DictWriter(file, fieldnames=rows[0], lineterminator='\n')
        writer.writeheader()
        for row in rows:
            writer.writerow({k: format(v, '.12g') if isinstance(v, float) else v for k, v in row.items()})


def energy(log_a, u):
    return 0.5 * u * u - log_a + 0.25 * exp(2 * log_a)


def rk4(state, dt):
    def rhs(state):
        v, u = state
        return u, 1 - exp(2 * v) / 2

    def add(state, rate, dt):
        return tuple(v + dt * d for v, d in zip(state, rate))

    k1 = rhs(state)
    k2 = rhs(add(state, k1, dt / 2))
    k3 = rhs(add(state, k2, dt / 2))
    k4 = rhs(add(state, k3, dt))
    return tuple(v + (dt / 6) * (a + 2 * b + 2 * c + d)
                 for v, a, b, c, d in zip(state, k1, k2, k3, k4))


def orbit(a0, subdivisions):
    dt = 1 / subdivisions
    state = (log(a0), 0.0)  # log amplitude and sharpness offset
    integral = 0.0
    initial = energy(*state[:2])
    drift = 0.0
    for k in range(20 * subdivisions):
        nxt = rk4(state, dt)
        drift = max(drift, abs(energy(*nxt[:2]) - initial))
        if state[1] < 0 <= nxt[1]:  # first return to the lower turning point
            fraction = -state[1] / (nxt[1] - state[1])
            period = (k + fraction) * dt
            q0, q1 = exp(2 * state[0]), exp(2 * nxt[0])
            integral += dt * fraction * (q0 + fraction * (q1 - q0) / 2)
            return dict(a0=a0, dt=dt, H0=initial, period=period,
                        cycle_mean_q=integral / period, max_H_error=drift)
        integral += 0.5 * dt * (exp(2 * state[0]) + exp(2 * nxt[0]))
        state = nxt
    raise RuntimeError('No return to the lower turning point')


def simulate_2d(power):
    n = 2 ** power
    eps, delta = 1 / n, 1 / sqrt(n)
    width = ceil(n ** 0.75)
    x, y = 0.7 * delta, 0.0
    h0 = energy(log(0.7), 0)
    seen_y = pair_error = window_error = short_drift = 0.0
    short_ode_error = 0.0
    ode = (log(0.7), 0.0)
    cumulative = array('d', [0.0])
    trace = []
    for k in range(n + 1):
        a, u = abs(x) / delta, y / delta
        q = a * a
        h = energy(log(a), u)
        if k * delta <= 3:
            short_drift = max(short_drift, abs(h - h0))
            short_ode_error = max(short_ode_error, hypot(log(a) - ode[0], u - ode[1]))
            ode = rk4(ode, delta)
        if k == n:
            break
        next_x = -(1 + y) * x
        pair = 0.5 * (q + next_x * next_x / eps)
        cumulative.append(cumulative[-1] + q)
        mid = k - (width - 1) / 2  # midpoint of the W sampled iterates ending at k
        window = None
        if k + 1 >= width:
            window = (cumulative[-1] - cumulative[k + 1 - width]) / width
            if n / 4 <= mid <= 3 * n / 4:
                window_error = max(window_error, abs(window - 2))
        if n / 4 <= k + 0.5 <= 3 * n / 4:
            pair_error = max(pair_error, abs(pair - 2))
        seen_y = max(seen_y, abs(y))
        if power == 12 and k % 8 == 0:
            trace.append(dict(time=(k + 0.5) * eps, pair=pair, window_time=mid * eps,
                              window='' if window is None else window))
        x, y = next_x, y + eps - x * x / 2
    return dict(power=power, epsilon=eps, W=width, pair_sup=pair_error,
                window_sup=window_error, y_sup=max(seen_y, abs(y)),
                short_H_drift=short_drift, short_ode_sup=short_ode_error,
                slow_H_change=h - h0), trace


def simulate_4d(power, zeta0):
    n = 2 ** power
    eps, delta = 1 / n, 1 / sqrt(n)
    width = ceil(n ** 0.75)
    # x = xi*v + zeta*v_perp at the initial angle.
    v1, v2 = cos(0.45), sin(0.45)
    x1, x2 = delta * (0.7 * v1 - zeta0 * v2), delta * (0.7 * v2 + zeta0 * v1)
    y = w = 0.0
    cov_prefix = [array('d', [0.0]) for _ in range(3)]
    pos_sup = cov_sup = pair_sup = tang_sup = 0.0
    for k in range(n):
        theta = 0.45 + OMEGA * w
        v1, v2 = cos(theta), sin(theta)
        xi, zeta = v1 * x1 + v2 * x2, -v2 * x1 + v1 * x2
        for series, value in zip(cov_prefix, (x1*x1, x1*x2, x2*x2)):
            series.append(series[-1] + value / eps)
        next_xi, next_zeta = -(1 + y) * xi, (1 - STABLE) * zeta
        x1n = next_xi * v1 - next_zeta * v2
        x2n = next_xi * v2 + next_zeta * v1
        mid = (k - (width - 1) / 2) * eps
        if k + 1 >= width and 0.25 <= mid <= 0.75:
            means = [(p[-1] - p[k + 1 - width]) / width for p in cov_prefix]
            rw = SPEED * mid
            c, s = cos(0.45 + OMEGA * rw), sin(0.45 + OMEGA * rw)
            pred = 2 * (1 + SLOPE * rw)
            cov_sup = max(cov_sup, sqrt((means[0] - pred * c*c)**2 +
                                        2 * (means[1] - pred * c*s)**2 +
                                        (means[2] - pred * s*s)**2))
        if 0.25 <= (k + 0.5) * eps <= 0.75:
            actual = (x1*x1 + x2*x2 + x1n*x1n + x2n*x2n) / (2 * eps)
            predicted = 2 * (1 + SLOPE * SPEED * (k + 0.5) * eps)
            pair_sup = max(pair_sup, abs(actual - predicted))
        y, w = (y + eps * (1 + SLOPE * w) - xi * xi / 2,
                w + eps * (SPEED + SLOPE * y) - OMEGA * (2 + y - STABLE) * xi * zeta)
        x1, x2 = x1n, x2n
        tang_err = abs(w - SPEED * (k+1) * eps)
        tang_sup = max(tang_sup, tang_err)
        pos_sup = max(pos_sup, hypot(y, tang_err))
    return dict(power=power, epsilon=eps, W=width, stable_a0=zeta0, position_sup=pos_sup,
                tangent_sup=tang_sup, pair_trace_sup=pair_sup, cov_window_sup=cov_sup)


def primitive(y):
    return (1 + y) * log1p(y) - y  # integral of log(1+y) from zero


def predicted_position(start_y, target_log_gain):
    target = primitive(start_y) + target_log_gain
    lo, hi = 0.0, 1.0
    if primitive(hi) <= target:
        raise ValueError('Bisection bracket too small')
    for _ in range(60):
        mid = (lo + hi) / 2
        if primitive(mid) < target:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def delay(power, case):
    n = 2 ** power
    eps = 1 / n
    if case == 'interior':
        y, log_a = -0.25, log(0.05)
    elif case == 'exponential':
        y, log_a = 0.0, -0.03 / eps
    else:
        y, log_a = 0.0, (0.25 if case == 'power_quarter' else 0.5) * log(eps)
    initial_y, initial_log = y, log_a
    log_peak = log(2) / 2
    cross = hit = None
    for k in range(2 * n):
        if cross is None and y >= 0:
            cross = k
        if hit is None and log_a >= 0:
            hit = (k, y)  # |x|/sqrt(eps) >= 1
        if log_a >= log_peak:  # exactly when the y update becomes nonpositive
            if hit is None or cross is None:
                raise RuntimeError('Event order violated')
            return dict(power=power, epsilon=eps, case=case, y0=initial_y, log_a0=initial_log,
                        k_cross=cross, k_hit=hit[0], k_peak=k, delay_steps=hit[0] - cross,
                        delay_slow=(hit[0] - cross) * eps, y_hit=hit[1], y_peak=y,
                        pred_y_hit=predicted_position(initial_y, -eps * initial_log),
                        pred_y_peak=predicted_position(initial_y, eps*(log_peak-initial_log)))
        # Tiny feedback may round to zero; log_a itself retains all accumulated contraction.
        log_a, y = log_a + log1p(y), y + eps * (1 - 0.5 * exp(2 * log_a))
    raise RuntimeError('Trajectory did not reach the first maximum')


def plot():
    # ReportLab Graphics is present in the bundled Codex Python on this host.
    try:
        import reportlab  # noqa: F401
    except ImportError:
        candidates = [Path.home()/'.cache/codex-runtimes/codex-primary-runtime/dependencies/python/bin/python3.12']
        python = next((str(path) for path in candidates if path.is_file()), None)
        if not python:
            raise SystemExit('Install reportlab in this Python to regenerate the PDF: python3 -m pip install reportlab')
    else:
        python = sys.executable
    subprocess.run([python, str(OUT/'plot.py')], check=True)


def main():
    cycles = [orbit(a0, steps) for a0 in (0.4, 0.7, 1.1) for steps in (128, 256)]
    two, four, traces, delays = [], [], [], []
    stable_draw = random.Random(SEED).uniform(0.4, 0.8)
    for p in POWERS:
        row, trace = simulate_2d(p)
        two.append(row)
        traces.extend(trace)
        four.append(simulate_4d(p, stable_draw))
        delays.extend(delay(p, case) for case in ('interior', 'power_quarter', 'power_half', 'exponential'))
    for name, rows in (('cycles.csv', cycles), ('gd2.csv', two), ('gd4.csv', four),
                       ('delay.csv', delays), ('trace.csv', traces)):
        write_table(name, rows)
    plot()
    print(f'M2: {len(two)} resolutions, {len(delays)} delay runs, seed {SEED}. Output: {OUT}')


if __name__ == '__main__':
    main()
