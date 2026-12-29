"""Recreate the vector figure with ReportLab. The figure is supplied prebuilt."""
from math import exp
from pathlib import Path

LAMBDA = .6010968657618356
INK, TEAL, CLAY, GREY = "#182E41", "#006B6A", "#AB512A", "#475C6B"
LINE, PALE = "#D2DFE1", "#DDF1EC"


def data(c):
    lo, hi = 2.3, 2.9
    for _ in range(50):
        x = (lo + hi) / 2
        y = (-8*x*x + (3+LAMBDA)*(8*x-5) + c*(-36-4*LAMBDA+40/x)
             + 8*(LAMBDA-3)*c*c/(x*x))
        if y > 0:
            lo = x
        else:
            hi = x
    n = 2*x-3+4*c/x
    d = 4*x*x-(5+4*c)*x+12*c-8*c*c/x
    return x, n/d, 1/d


def profile():
    size = 1024
    h = .25/size
    grid = [data(j*h) for j in range(size+1)]
    areas = [(0., 0.)]
    for j in range(size):
        mid = data((j+.5)*h)
        areas.append(tuple(areas[-1][i-1] + h*(grid[j][i]+4*mid[i]+grid[j+1][i])/6
                           for i in [1,2]))
    values = []
    for j in range(size, -1, -4):
        length = 2*exp(areas[j][0]-areas[-1][0])
        r = grid[j][0]*length
        values.append((r, exp(-areas[j][1]), length-j*h*length*length/r))
    assert abs(values[0][0]-4.690786261542434)<1e-11
    assert abs(values[-1][2]-1.916549621963423)<1e-11
    return values


def draw():
    import reportlab
    from reportlab.pdfgen.canvas import Canvas
    from reportlab.pdfbase import pdfmetrics
    from reportlab.pdfbase.ttfonts import TTFont
    from reportlab.lib.colors import HexColor

    path = Path(__file__).with_suffix(".pdf")
    # Embed the Vera faces bundled with ReportLab for print and screen.
    fonts = Path(reportlab.__file__).resolve().parent / "fonts"
    for face in ("Vera", "VeraBd"):
        pdfmetrics.registerFont(TTFont(face, str(fonts / (face + ".ttf"))))
    fig = Canvas(str(path), pagesize=(492, 174), invariant=1,
                 pageCompression=1, initialFontName="Vera")
    fig.setTitle("Limiting lapse and enclosed mass in horizon units")
    fig.setAuthor("Jan Vorel")
    grid = profile()
    start, stop = grid[0][0], grid[-1][0]
    a0, mu = grid[0][1], grid[-1][2]

    def text(x, y, string, col=GREY, size=9, bold=False, align="left"):
        fig.setFillColor(HexColor(col))
        fig.setFont("VeraBd" if bold else "Vera", size)
        {"left":fig.drawString,"mid":fig.drawCentredString,
         "right":fig.drawRightString}[align](x, y, string)

    def line(points, col, width=1, dashed=False):
        fig.saveState()
        fig.setLineWidth(width)
        fig.setLineJoin(1)
        fig.setStrokeColor(HexColor(col))
        if dashed:
            fig.setDash([4, 2.5])
        p = fig.beginPath()
        p.moveTo(*points[0])
        for x,y in points[1:]:
            p.lineTo(x,y)
        fig.drawPath(p, fill=0)
        fig.restoreState()

    def panel(x0,x1,left,right,low,high,xlabels,ylabels,title):
        X = lambda r:x0+(x1-x0)*(r-left)/(right-left)
        Y = lambda v:35+106*(v-low)/(high-low)
        fig.setFillColor(HexColor(PALE))
        fig.rect(X(start),35,X(stop)-X(start),106,fill=1,stroke=0)
        for value in ylabels:
            y=Y(value)
            line([(x0,y),(x1,y)],LINE,.5)
            text(x0-5,y-3,f"{value:.2f}",size=8,align="right")
        for value in xlabels:
            x=X(value)
            line([(x,35),(x,32)],GREY,.55)
            text(x,22,str(value),size=8,align="mid")
        line([(x0,141),(x0,35),(x1,35)],GREY,.6)
        text(x0,152,title,INK,9,True)
        text((x0+x1)/2,6,"Radius in horizon units",size=8.5,align="mid")
        return X,Y

    X,Y=panel(30,232,1,9,.977,1.003,[1,3,5,7,9],[.98,.99,1],"(a)  Lapse factor A(r)")
    line([(X(1),Y(1)),(X(9),Y(1))],CLAY,1.3,True)
    line([(X(1),Y(a0))]+[(X(r),Y(a)) for r,a,m in grid]+[(X(9),Y(1))],TEAL,2)
    text(X(1.2),Y(.9838),"0.98204",TEAL,8.5,True)
    text(X(1.2),Y(.9966),"Reissner-Nordström",CLAY,8.0)
    text(X(5.65),Y(.9918),"Outer vacuum",TEAL,8.5)
    text(X(5),Y(.9780),"Layer",INK,8.0,align="mid")

    X,Y=panel(279,483,4,24,1.73,2.01,[4,8,12,16,20,24],[1.75,1.80,1.85,1.90,1.95,2],
              "(b)  Twice the enclosed mass 2m(r)")
    rn = [4+j/20 for j in range(401)]
    line([(X(r),Y(2-1/r)) for r in rn],CLAY,1.35,True)
    line([(X(r),Y(2-1/r)) for r in rn if r<start]+[(X(r),Y(m)) for r,a,m in grid]
         +[(X(24),Y(mu))],TEAL,2)
    text(X(23.6),Y(mu)-15,"Limit  1.91655",TEAL,8.3,True,"right")
    text(X(23.6),Y(1.975),"Reissner-Nordström",CLAY,8.0,False,"right")
    fig.showPage()
    fig.save()


if __name__=="__main__":
    draw()
