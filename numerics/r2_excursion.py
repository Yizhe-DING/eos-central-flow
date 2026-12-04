"""Generate the boundary-seed sweep and its vector figure.

Run with Python 3 and ReportLab: python3 numerics/r2_excursion.py
No random input. Each published digit and maximizing step is verified by
independent Decimal runs at 80 and 120 significant digits.
"""

import csv
from decimal import Decimal as D, localcontext
from math import log2
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas


ROOT = Path(__file__).resolve().parent
ENERGIES = (0, 1, 2, 4, 8, 16, 32)
DENOMINATORS = (1024, 4096, 16384)
COLORS = ("#8d4617", "#206687", "#4a845f")
INK, GRAY, GRID = "#202d37", "#53626d", "#dce2e5"


def solve(n, energy, digits):
    with localcontext() as ctx:
        ctx.prec, ctx.Emin, ctx.Emax = digits, -999999, 999999
        eps = 1 / D(n)
        x0 = eps.sqrt() * D(-energy).exp()
        x, y = x0, D(0)
        peak, argmax = D(0), 0
        # The scalar loss is (2+y)x²/2 + x³/4 - εy. Evaluate both
        # coordinate gradients at the same point; include k=n (slow time 1).
        for k in range(1, n+1):
            x, y = -(1+y+3*x/4)*x, y+eps-x*x/2
            if abs(y) > peak:
                peak, argmax = abs(y), k
        scale = (eps*(1+energy)).sqrt()
        numbers = (x0, peak, scale, peak/scale)
        return (n, energy, argmax, *(format(v, ".12g") for v in numbers))


def figure(rows):
    page = Canvas(str(ROOT/"r2_excursion.pdf"), pagesize=(554, 225), invariant=1)
    page.setTitle("Seed energy and the maximum gradient-descent excursion")
    x0s, w, bottom, height = (31, 310), 214, 48, 127

    def text(x, y, value, size=9, color=INK, bold=False, align="left"):
        page.setFont("Helvetica-Bold" if bold else "Helvetica", size)
        page.setFillColor(HexColor(color))
        {"left": page.drawString, "center": page.drawCentredString,
         "right": page.drawRightString}[align](x, y, value)

    def xy(panel, energy, value):
        x = x0s[panel] + 4 + (w-8) * log2(1+energy)/log2(33)
        y = bottom + height * value / ((0.28, 1.6)[panel])
        return x, y

    def path(points, color, width=1.2, closed=False):
        p = page.beginPath()
        p.moveTo(*points[0])
        for point in points[1:]:
            p.lineTo(*point)
        page.setStrokeColor(HexColor(color))
        page.setFillColor(HexColor(color))
        page.setLineWidth(width)
        if closed:
            p.close()
        page.drawPath(p, stroke=not closed, fill=closed)

    def marker(x, y, index, color):
        page.setFillColor(HexColor(color))
        if index == 0:
            page.circle(x, y, 2.45, fill=1, stroke=0)
        elif index == 1:
            page.rect(x-2.25, y-2.25, 4.5, 4.5, fill=1, stroke=0)
        else:
            path([(x, y+2.9), (x-2.75, y-2), (x+2.75, y-2)], color, closed=True)

    text(x0s[0], 208, "A   Maximum position error", 12, bold=True)
    text(x0s[1], 208, "B   Error divided by √(ε(1 + E))", 12, bold=True)
    for i, n in enumerate(DENOMINATORS):
        lx = x0s[0]+i*75
        marker(lx+3, 191, i, COLORS[i])
        text(lx+10, 188, f"ε = 1/{n}", 8)
    path([(310, 188), (324, 188), (324, 195), (310, 195)], "#9cafba", closed=True)
    text(329, 188, "Range across all three step sizes", 8)
    for i, ticks in enumerate(((0, .05, .1, .15, .2, .25), (0, .4, .8, 1.2, 1.6))):
        x0 = x0s[i]
        for tick in ticks:
            _, y = xy(i, 0, tick)
            path([(x0, y), (x0+w, y)], GRID, .45)
            text(x0-5, y-2.7, f"{tick:g}", 8, GRAY, align="right")
        path([(x0, bottom+height), (x0, bottom), (x0+w, bottom)], GRAY, .65)
        for e in ENERGIES:
            x, _ = xy(i, e, 0)
            path([(x, bottom), (x, bottom-3)], GRAY, .65)
            text(x, bottom-13, str(e), 8, GRAY, align="center")
        text(x0+w/2, bottom-27, "Entry energy E  (log scale in 1 + E)", 8.5, align="center")

    for i, n in enumerate(DENOMINATORS):
        points = [xy(0, e, float(p)) for den, e, _, _, p, _, _ in rows if den == n]
        path(points, COLORS[i])
        for x, y in points:
            marker(x, y, i, COLORS[i])
    lower, upper = [], []
    for e in ENERGIES:
        ratios = [float(row[-1]) for row in rows if row[1] == e]
        lower.append(xy(1, e, min(ratios)))
        upper.append(xy(1, e, max(ratios)))
    path(lower + upper[::-1], "#9cafba", closed=True)
    for low, high in zip(lower, upper):
        path([low, high], "#334e60", 1.25)
        for x, y in (low, high):
            path([(x-1.6, y), (x+1.6, y)], "#334e60", .75)
    text(31, 5, "T = 1. All three step sizes exceed the sufficient cutoff in the theorem.",
         8, GRAY)
    page.showPage()
    page.save()


def main():
    rows = []
    for n in DENOMINATORS:
        for energy in ENERGIES:
            row = solve(n, energy, 80)
            if row != solve(n, energy, 120):
                raise ArithmeticError(f"precision mismatch at n={n}, E={energy}")
            rows.append(row)
    with (ROOT/"r2_excursion.csv").open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow("inv_eps E first_argmax_step x0 max_abs_y scale normalized_max".split())
        writer.writerows(rows)
    figure(rows)


if __name__ == "__main__":
    main()
