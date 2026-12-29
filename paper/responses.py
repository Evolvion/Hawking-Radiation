"""Plot three finite-temperature diagnostics from checks/transition.csv."""
import csv
from math import log10
from pathlib import Path

import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

INK, TEAL, CLAY, GREY = "#182E41", "#006B6A", "#AB512A", "#475C6B"
LINE, PALE = "#D2DFE1", "#E6F3F0"
STYLES = [(TEAL, [], 1.65), (CLAY, [4.1, 2.0], 1.35), (INK, [1.1, 1.75], 1.3)]
DATA = Path(__file__).resolve().parents[1] / "checks" / "transition.csv"


def draw():
    with DATA.open() as stream:
        rows = [(r["kind"], *[float(r[field]) for field in
                 ("tau", "radius", "fraction", "value")]) for r in csv.DictReader(stream)]
    assert len(rows) == 5666
    fonts = Path(reportlab.__file__).resolve().parent / "fonts"
    for face in ("Vera", "VeraBd"):
        pdfmetrics.registerFont(TTFont(face, str(fonts / (face + ".ttf"))))
    fig = Canvas(str(Path(__file__).with_suffix(".pdf")), pagesize=(492, 191),
                 invariant=1, pageCompression=1, initialFontName="Vera")
    fig.setTitle("Spherical power differences and radial response at fixed temperature")
    fig.setAuthor("Jan Vorel")

    def label(x, y, value, color=GREY, size=7.6, bold=False, align="left"):
        fig.setFillColor(HexColor(color))
        fig.setFont("VeraBd" if bold else "Vera", size)
        {"left": fig.drawString, "mid": fig.drawCentredString,
         "right": fig.drawRightString}[align](x, y, str(value).replace("-", "−"))

    def line(points, color=GREY, dash=(), width=.55):
        fig.saveState()
        fig.setLineWidth(width)
        fig.setLineJoin(1)
        fig.setStrokeColor(HexColor(color))
        if dash:
            fig.setDash(dash)
        path = fig.beginPath()
        path.moveTo(*points[0])
        for x, y in points[1:]:
            path.lineTo(x, y)
        fig.drawPath(path, fill=0)
        fig.restoreState()

    def panel(x0, x1, bounds, ticks, title, xlabel, labels, curves, fmt=None, log=False):
        left, right, low, high = bounds
        X = lambda x: x0 + (x1 - x0) * (x - left) / (right - left)
        Y = lambda y: 64 + 106 * (y - low) / (high - low)
        fig.setFillColor(HexColor(PALE))
        fig.rect(x0, 64, x1 - x0, Y(0) - 64, fill=1, stroke=0)
        for y in ticks[1]:
            line([(x0, Y(y)), (x1, Y(y))], GREY if not y else LINE,
                 (), .74 if not y else .46)
            label(x0-4, Y(y)-2.5, y, align="right")
        for x in ticks[0]:
            line([(X(x), 64), (X(x), 61)])
            if log:
                label(X(x)-7, 51, "10", size=7.1)
                label(X(x)+2, 54, x, size=5.8)
            else:
                label(X(x), 51, fmt(x) if fmt else x, size=7.2, align="mid")
        line([(x0, 170), (x0, 64), (x1, 64)])
        label(x0, 180, title, INK, 8.6, True)
        label((x0+x1)/2, 38, xlabel, INK, 8, align="mid")
        for n, (legend, samples) in enumerate(zip(labels, curves)):
            points = sorted(samples)
            assert points and all(left-1e-8 <= x <= right+1e-8 and low <= y <= high
                                  for x, y in points)
            style = STYLES[n]
            line([(X(x), Y(y)) for x, y in points], *style)
            y = 25.5 - 10.4*n
            line([(x0+2, y+2), (x0+20, y+2)], *style)
            label(x0+25, y, legend, INK, 7.6)

    panel(23, 150, (.04, .06, -15, 15),
          ([.04, .045, .05, .055, .06], [-15, -10, -5, 0, 5, 10, 15]),
          "(a)  Slope difference × 10³", "Temperature",
          ["Cold arc", "Full release at 6", "24% release at 6.4"],
          [[(t, 1000*v) for kind, t, s, f, v in rows if (kind, s, f) == select]
           for select in [("arc", 0, 1), ("trial", 6, 1), ("trial", 6.4, .24)]],
          fmt=lambda x: f"{x:.3f}")
    panel(185, 316, (5, 7.5, -6, 19),
          ([5, 5.5, 6, 6.5, 7, 7.5], [-5, 0, 5, 10, 15]),
          "(b)  Lapse response × 10³", "Layer radius s",
          ["Temperature 0.056", "Temperature 0.056790", "Temperature 0.058"],
          [[(s, 1000*t*v) for kind, t, s, f, v in rows
            if kind == "u" and t == temp and 5 <= s <= 7.5]
           for temp in [.056, .05679, .058]])
    panel(354, 478, (-6, -2, -.5, 1.7),
          ([-6, -5, -4, -3, -2], [-.5, 0, .5, 1, 1.5]),
          "(c)  Response / (s − 1)", "Horizon offset s − 1",
          ["Temperature 0.70", "Temperature 0.90", "Temperature 0.95"],
          [[(log10(s-1), t*v/(s-1)) for kind, t, s, f, v in rows
            if kind == "u" and t == temp]
           for temp in [.70, .90, .95]], log=True)
    fig.showPage()
    fig.save()


if __name__ == "__main__":
    draw()
