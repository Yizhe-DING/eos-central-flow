"""Render the fourth-round action and exit measurements from the archived CSV.

All data transforms, reference curves and the fitted intercept use Decimal.
Only page coordinates are converted to rendering points.
"""
import csv
from decimal import Decimal as D, getcontext
from pathlib import Path

from r3_action_figure import GRID, INK, MUTED, Page

HERE = Path(__file__).resolve().parent
getcontext().prec = 72
BLUE = (0.03, 0.32, 0.50)
RUST = (0.66, 0.24, 0.09)


def panel(page, left, right, xrange, yrange, xticks, yticks):
    bottom, top = 39, 139

    def project(x, y):
        return (left + (right-left)*float((x-xrange[0])/(xrange[1]-xrange[0])),
                bottom + (top-bottom)*float((y-yrange[0])/(yrange[1]-yrange[0])))

    for y in yticks:
        _, pos = project(xrange[0], y)
        page.line([(left, pos), (right, pos)], GRID, 0.5)
        label = f"{y:g}"
        page.text(left-4-4.1*len(label), pos-2.5, label, 7.3, rgb=MUTED)
    for x in xticks:
        pos, _ = project(x, yrange[0])
        label = f"{x:g}"
        page.line([(pos, bottom), (pos, bottom-2.5)], MUTED)
        page.text(pos-1.9*len(label), bottom-12, label, 7.4, rgb=MUTED)
    page.line([(left, top), (left, bottom), (right, bottom)], MUTED)
    return project


def main():
    with (HERE/"r4_samples.csv").open(newline="") as stream:
        samples = list(csv.DictReader(stream))
    page = Page()
    left = panel(page, 26, 206, (D(0), D(".5")), (D("-.35"), D("1.05")),
                 [D(0), D(".25"), D(".5")], [D("-.25"), D(0), D(".5"), D(1)])
    page.text(26, 172, "Drift of the measured action", 11, "F2")
    page.text(26, 155, "log[I(t) / I(0)]", 8.5, rgb=MUTED)
    page.text(92, 12, "Slow time t", 8.4)
    for model, rate, color, shape in [(0, D(2), BLUE, "square"), (5, D("-.5625"), RUST, "diamond")]:
        rows = [r for r in samples if r["section"] == "S1" and int(r["model"]) == model
                and int(r["denominator"]) == 1000000]
        rows.sort(key=lambda r: int(r["step"]))
        if len(rows) != 11 or int(rows[0]["step"]) != 0:
            raise ValueError(f"Unexpected grid for scalar model {model}")
        initial = D(rows[0]["action"])
        page.line([left(D(0), D(0)), left(D(".5"), rate*D(".5"))], color, 1)
        for row in rows:
            time = D(row["step"])/D(row["denominator"])
            pos = left(time, (D(row["action"])/initial).ln())
            page.marker(*pos, shape, color, size=1.8)
    page.text(141, 130, "rate 2", 7.8, rgb=BLUE)
    page.text(117, 56, "rate -0.5625", 7.8, rgb=RUST)
    right = panel(page, 263, 439, (D("6.5"), D("14.2")), (D(3), D("9.25")),
                  list(map(D, [7, 9, 11, 13])), list(map(D, [3, 5, 7, 9])))
    page.text(263, 172, "First exit from the quarter-tube", 10.8, "F2")
    page.text(263, 155, "Exit slow time", 8.5, rgb=MUTED)
    page.text(310, 12, "log inverse step size", 8.4)
    exits = []
    for row in samples:
        if row["section"] == "S4":
            eps = D(row["model"])/D(row["denominator"])
            exits.append((-(eps.ln()), D(row["step"])*eps))
    if len(exits) != 7:
        raise ValueError("Expected seven first exits")
    slope = D(".75")
    intercept = sum(y-slope*x for x, y in exits)/len(exits)
    x0, x1 = min(x for x, _ in exits), max(x for x, _ in exits)
    page.line([right(x, slope*x+intercept) for x in (x0, x1)], MUTED, 1, (3, 2))
    for x, y in exits:
        page.marker(*right(x, y), "square", BLUE, size=2.2)
    page.text(269, 126, "Reference slope 3/4", 7.8, rgb=INK)
    page.save(HERE/"r4_figure.pdf")


if __name__ == "__main__":
    main()
