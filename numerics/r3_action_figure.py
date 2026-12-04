"""Reproduce the two-panel action figure from r3_action.csv (Python standard library)."""

import csv
import math
import zlib
from decimal import Decimal
from pathlib import Path

HERE = Path(__file__).resolve().parent
WIDTH, HEIGHT = 444, 185  # PostScript points
INK = (0.12, 0.16, 0.20)
MUTED = (0.29, 0.33, 0.36)
GRID = (0.85, 0.87, 0.88)
MODELS = {
    "sliding": ((0.00, 0.36, 0.58), "square", "Sliding"),
    "sliding_quartic": ((0.55, 0.24, 0.49), "diamond", "Sliding + quartic"),
    "confinement": ((0.76, 0.29, 0.05), "triangle", "Confinement"),
}
STEPS = {
    10_000: ((0.42, 0.46, 0.49), "triangle", [3, 2]),
    100_000: ((0.15, 0.47, 0.60), "diamond", [1.4, 1.8]),
    1_000_000: ((0.03, 0.20, 0.34), "square", []),
}


class Page:
    """A single PDF page with lines, polygons and standard PDF fonts."""

    def __init__(self):
        self.commands = []

    def color(self, rgb, stroke=False):
        self.commands.append(" ".join(f"{n:.3f}" for n in rgb) + (" RG" if stroke else " rg"))

    def line(self, points, rgb=INK, width=0.65, dash=()):
        self.color(rgb, stroke=True)
        self.commands.append(f"[{' '.join(map(str, dash))}] 0 d {width:.2f} w")
        self.path(points)
        self.commands.append("S")

    def path(self, points):
        for i, (x, y) in enumerate(points):
            self.commands.append(f"{x:.3f} {y:.3f} {'m' if i == 0 else 'l'}")

    def marker(self, x, y, shape, rgb, size=1.65):
        vertices = {
            "square": [(-1, -1), (1, -1), (1, 1), (-1, 1)],
            "diamond": [(0, 1.38), (1.38, 0), (0, -1.38), (-1.38, 0)],
            "triangle": [(0, 1.36), (1.28, -0.88), (-1.28, -0.88)],
        }[shape]
        self.color((1, 1, 1))
        self.color(rgb, stroke=True)
        self.commands.append("[] 0 d 0.85 w")
        self.path([(x + size * dx, y + size * dy) for dx, dy in vertices])
        self.commands.append("h B")

    def text(self, x, y, string, size=8, font="F1", rgb=INK):
        escaped = string.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")
        self.color(rgb)
        self.commands.append(f"BT /{font} {size} Tf 1 0 0 1 {x:.2f} {y:.2f} Tm ({escaped}) Tj ET")

    def save(self, path):
        data = zlib.compress("\n".join(self.commands).encode("ascii"), level=9)
        objects = [
            b"<< /Type /Catalog /Pages 2 0 R >>",
            b"<< /Type /Pages /Count 1 /Kids [3 0 R] >>",
            (f"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {WIDTH} {HEIGHT}] "
             "/Resources << /Font << /F1 4 0 R /F2 5 0 R /F3 6 0 R /F4 7 0 R >> >> "
             "/Contents 8 0 R >>").encode("ascii"),
        ]
        for face in ["Helvetica", "Helvetica-Bold", "Helvetica-Oblique", "Symbol"]:
            objects.append(f"<< /Type /Font /Subtype /Type1 /BaseFont /{face} >>".encode("ascii"))
        objects.append(f"<< /Length {len(data)} /Filter /FlateDecode >>\nstream\n".encode() + data + b"\nendstream")
        document = bytearray(b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n")
        offsets = [0]
        for i, obj in enumerate(objects, 1):
            offsets.append(len(document))
            document.extend(f"{i} 0 obj\n".encode() + obj + b"\nendobj\n")
        start = len(document)
        document.extend(f"xref\n0 {len(offsets)}\n0000000000 65535 f \n".encode())
        for offset in offsets[1:]:
            document.extend(f"{offset:010d} 00000 n \n".encode())
        document.extend(f"trailer\n<< /Size {len(offsets)} /Root 1 0 R >>\nstartxref\n{start}\n%%EOF\n".encode())
        path.write_bytes(document)


def read_samples():
    samples = {}
    with (HERE / "r3_action.csv").open(newline="", encoding="utf-8") as file:
        for row in csv.DictReader(file):
            if Decimal(row["q0"]) != 1:
                continue
            key = row["model"], int(row["inv_eps"])
            time, action = Decimal(row["t"]), Decimal(row["I"])
            if time * key[1] != int(row["k"]):
                raise ValueError(f"Inconsistent slow time in {key}, k={row['k']}")
            samples.setdefault(key, []).append((time, action))
    grid = [Decimal(j) / 10 for j in range(11)]
    for model in MODELS:
        for step in STEPS:
            trace = samples[model, step]
            trace.sort()
            if [t for t, _ in trace] != grid:
                raise ValueError(f"Expected 11 distinct observations for {(model, step)}")
    if len({series[0][1] for series in samples.values()}) != 1:
        raise ValueError("The plotted models must start with the same action")
    return samples


def limit(model, t, initial):
    if model == "confinement":
        return initial * math.exp(2 * t)
    if model == "sliding_quartic":
        return initial * math.exp((t + t * t / 2) / 4)  # psi = 1/64
    return initial


def axes(page, left, right, y_pixel, y_ticks):
    bottom, top = 43, 139
    for value, label in y_ticks:
        height = y_pixel(value)
        page.line([(left - 2, height), (right, height)], GRID, 0.42)
        page.text(left - 4.5 - 4.1 * len(label), height - 2.4, label, 7.6, rgb=MUTED)
    page.line([(left, top), (left, bottom), (right, bottom)], MUTED)
    for t, label in [(0, "0"), (0.25, "0.25"), (0.5, "0.5"), (0.75, "0.75"), (1, "1")]:
        x = left + (right - left) * t
        page.line([(x, bottom), (x, bottom - 2.5)], MUTED)
        page.text(x - 1.9 * len(label), bottom - 11.5, label, 7.6, rgb=MUTED)
    page.text((left + right) / 2 - 20, bottom - 22, "Slow time", 8)
    page.text((left + right) / 2 + 17, bottom - 22, "t", 8, "F3")
    return lambda t: left + (right - left) * float(t)


def exponent(page, x, y, power):
    page.text(x, y, "10", 8)
    page.text(x + 9.1, y + 3.2, f"-{power}", 6.3)


def main():
    samples = read_samples()
    page = Page()
    page.text(7, 169, "(a)  Instantaneous action", 11.0, "F2")
    page.text(228, 169, "(b)  Sliding residual", 11.0, "F2")
    page.text(7, 153, "11 GD samples at", 8, rgb=MUTED)
    page.text(74, 153, "e", 8.8, "F4", MUTED)
    page.text(79, 153, "=", 8, rgb=MUTED)
    exponent(page, 86.5, 153, 6)
    page.text(106, 153, "|   Lines: proven limits", 8, rgb=MUTED)
    page.text(228, 153, "11 times per step size; both panels use", 8, rgb=MUTED)
    page.text(368.5, 153, "q", 8, "F3", MUTED)
    page.text(373.2, 151.2, "0", 5.8, rgb=MUTED)
    page.text(378, 153, "= 1", 8, rgb=MUTED)
    page.text(7, 143.5, "I", 8.4, "F3")
    page.text(12.5, 143.5, "(log scale)", 7.6, rgb=MUTED)
    page.text(228, 143.5, "1000 (", 8)
    page.text(250.5, 143.5, "I", 8, "F3")
    page.text(254.2, 143.5, "-", 8)
    page.text(259.0, 143.5, "I", 8, "F3")
    page.text(261.6, 141.8, "0", 5.8)
    page.text(265.5, 143.5, ")", 8)

    def left_y(value):
        return 43 + 96 * math.log(value / 0.059) / math.log(0.555 / 0.059)

    def right_y(value):
        return 43 + 96 * (value + 1.0) / 2.60

    left_x = axes(page, 30, 207, left_y, [(a, str(a)) for a in [0.06, 0.1, 0.2, 0.3, 0.5]])
    right_x = axes(page, 247, 433, right_y, [(a, f"{a:g}") for a in [-1, -0.5, 0, 0.5, 1, 1.5]])
    page.line([(right_x(0), right_y(0)), (right_x(1), right_y(0))], MUTED, 0.72)
    fine = max(STEPS)
    initial = float(samples["sliding", fine][0][1])
    for model, (color, _, _) in MODELS.items():
        page.line([(left_x(i / 200), left_y(limit(model, i / 200, initial))) for i in range(201)], color, 1.05)
    for model, (color, shape, _) in MODELS.items():
        for t, action in samples[model, fine]:
            page.marker(left_x(t), left_y(float(action)), shape, color, 1.52)
    for step, (color, shape, dash) in STEPS.items():
        rows = samples["sliding", step]
        start = rows[0][1]
        points = [(right_x(t), right_y(float(1000 * (action - start)))) for t, action in rows]
        page.line(points, color, 0.82, dash)
        for x, y in points:
            page.marker(x, y, shape, color, 1.6)

    for x, (color, shape, label) in zip([11, 61, 138], MODELS.values()):
        page.marker(x, 8.2, shape, color, 1.85)
        page.text(x + 5.2, 5.8, label, 8)
    page.text(233, 5.8, "e", 9, "F4")
    page.text(239, 5.8, "=", 8)
    for x, (step, (color, shape, dash)) in zip([258, 318, 378], STEPS.items()):
        page.line([(x - 5, 8.1), (x + 9, 8.1)], color, 0.82, dash)
        page.marker(x + 2, 8.1, shape, color)
        exponent(page, x + 12, 5.8, len(str(step)) - 1)
    page.save(HERE / "r3_action_figure.pdf")


if __name__ == "__main__":
    main()
