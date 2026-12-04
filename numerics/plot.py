"""Render the M2 tables with ReportLab Graphics (vector PDF)."""

import csv
from math import log10
from pathlib import Path

from reportlab.graphics import renderPDF
from reportlab.graphics.charts.lineplots import LinePlot
from reportlab.graphics.shapes import Drawing, Line, String
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parent
BLUE, RED, GREEN = '#266495', '#bb4c30', '#197566'
DARK, GRID = HexColor('#25333d'), HexColor('#dce2e5')


def table(filename):
    with (ROOT / filename).open(encoding='utf-8') as file:
        return list(csv.DictReader(file))


def panel(page, x, y, title, xlabel, ylabel, series, bounds, ticks, legend):
    width, height = 380, 221
    left, bottom, plot_w, plot_h = 53, 38, 304, 125
    drawing = Drawing(width, height)
    drawing.add(String(4, height - 13, title, fontName='Helvetica-Bold', fontSize=12, fillColor=DARK))
    drawing.add(String(left, height - 54, ylabel, fontSize=9, fillColor=DARK))
    graph = LinePlot()
    graph.x, graph.y, graph.width, graph.height = left, bottom, plot_w, plot_h
    graph.data = [line[1] for line in series]
    graph.xValueAxis.valueMin, graph.xValueAxis.valueMax = bounds[0]
    graph.yValueAxis.valueMin, graph.yValueAxis.valueMax = bounds[1]
    graph.xValueAxis.valueSteps, graph.yValueAxis.valueSteps = ticks
    graph.xValueAxis.labels.fontSize = graph.yValueAxis.labels.fontSize = 8
    graph.xValueAxis.strokeColor = graph.yValueAxis.strokeColor = DARK
    graph.yValueAxis.visibleGrid = 1
    graph.yValueAxis.gridStrokeColor = GRID
    graph.yValueAxis.gridStrokeWidth = 0.4
    graph.yValueAxis.gridEnd = left + plot_w
    graph.xValueAxis.labels.dy = -2
    for i, (color, _) in enumerate(series):
        graph.lines[i].strokeColor = HexColor(color)
        graph.lines[i].strokeWidth = 1.35
    drawing.add(graph)
    drawing.add(String(left + plot_w / 2, 9, xlabel, fontSize=9, textAnchor='middle', fillColor=DARK))
    lx = left
    for label, color, advance in legend:
        drawing.add(Line(lx, height - 32, lx+14, height - 32, strokeColor=HexColor(color), strokeWidth=1.6))
        drawing.add(String(lx+18, height - 35, label, fontSize=8, fillColor=DARK))
        lx += advance
    renderPDF.draw(drawing, page, x, y)


def main():
    two, four, trace, delays = [table(f) for f in ('gd2.csv','gd4.csv','trace.csv','delay.csv')]
    page = Canvas(str(ROOT/'m2.pdf'), pagesize=(800, 535), invariant=1)
    page.setTitle('M2: transverse oscillations and delayed loss of stability')
    page.setFont('Helvetica-Bold', 17)
    page.setFillColor(DARK)
    page.drawString(22, 507, 'Transverse oscillations and delayed loss of stability')
    page.setFont('Helvetica', 10)
    page.drawString(22, 490, 'Fixed-step gradient descent, eta = 1. Each refinement halves the transverse scale.')
    pairs = [(float(r['time']), float(r['pair'])) for r in trace]
    windows = [(float(r['window_time']), float(r['window'])) for r in trace if r['window']]
    max_q = max(q for _,q in pairs)
    qcap = 2 * (1 + int(max_q / 2))
    panel(page, 17, 253, 'A   Two-dimensional GD at epsilon = 2^-12', 'Slow time, epsilon k',
          'Squared amplitude / epsilon', [(BLUE, pairs), (RED, windows), (GREEN, [(0,2),(1,2)])],
          ((0,1),(0,qcap)), ([0,.25,.5,.75,1],list(range(0,qcap+1,2))),
          [('Adjacent pair',BLUE,90),('Window',RED,67),('Prediction',GREEN,80)])
    def errors(rows, key):
        return [(int(row['power']),log10(float(row[key]))) for row in rows]
    series = [(BLUE,errors(two,'pair_sup')),(RED,errors(two,'window_sup')),(GREEN,errors(four,'cov_window_sup'))]
    panel(page, 405, 253, 'B   Maximum error over interior window centers', 'Resolution p, epsilon = 2^-p',
          'log10(error)', series, ((8,18),(-2,1.3)), ([8,10,12,14,16,18],[-2,-1,0,1]),
          [('2D pair',BLUE,70),('2D window',RED,84),('4D covariance',GREEN,95)])
    series = [(BLUE,errors(four,'position_sup')),(RED,errors(four,'tangent_sup'))]
    eymin = min(y for _,s in series for _,y in s)
    low = int(eymin // 1)
    panel(page, 17, 21, 'C   Four-dimensional GD with a rotating eigenvector', 'Resolution p, epsilon = 2^-p',
          'log10(maximum position error)', series, ((8,18),(low,0)), ([8,10,12,14,16,18],list(range(low,1))),
          [('Valley position',BLUE,100),('Tangential coordinate',RED,130)])
    keys = [('interior',BLUE,'Interior'),('power_half',RED,'Power 1/2'),('exponential',GREEN,'Exponential')]
    delay_series=[]
    for key,color,label in keys:
        points=[(int(r['power']),float(r['y_hit'])/float(r['pred_y_hit'])) for r in delays if r['case']==key]
        delay_series.append((color,points))
    ratios=[y for _,s in delay_series for _,y in s]
    lo=min(.95,min(ratios)-.01)
    hi=max(1.05,max(ratios)+.01)
    panel(page,405,21, 'D   Transverse recovery after crossing', 'Resolution p, epsilon = 2^-p',
          'Observed / predicted position at amplitude threshold', delay_series, ((8,18),(lo,hi)),
          ([8,10,12,14,16,18],[v/100 for v in range(75,121,5) if lo<=v/100<=hi]),
          [(label,color,94) for _,color,label in keys])
    page.showPage()
    page.save()


if __name__ == '__main__':
    main()
