#!/usr/bin/env python3
"""Create the two vector figures included by jones-arborescent.tex."""
from pathlib import Path
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

INK = HexColor("#192b3a")
TEAL = HexColor("#006e70")
MUTED = HexColor("#50687b")
PALE = HexColor("#eaf5f3")


def label(x, y, s, font="Times-Italic", size=13, color=INK):
    c.setFillColor(color)
    c.setFont(font, size)
    c.drawCentredString(x, y, s)


def segment(a, b, color=INK, width=1.1):
    c.setLineCap(1)
    c.setStrokeColor(color)
    c.setLineWidth(width)
    c.line(*a, *b)


def node(x, y, color=TEAL):
    c.setFillColor(color)
    c.circle(x, y, 3.2, stroke=0, fill=1)


def box(x, y, text, w, h):
    c.setStrokeColor(INK)
    c.setFillColor(PALE)
    c.setLineWidth(.9)
    c.roundRect(x-w/2, y-h/2, w, h, 2, stroke=1, fill=1)
    label(x, y-4, text)


def connector():
    c.setPageSize((400, 106))
    for sign in (-1, 1):
        y = 53+sign*9
        z = 53+sign*39
        p = c.beginPath()
        p.moveTo(48, y)
        p.lineTo(26, y)
        p.curveTo(5, y, 5, z, 26, z)
        p.lineTo(196, z)
        p.curveTo(217, z, 217, y, 196, y)
        p.lineTo(48, y)
        c.setStrokeColor(INK)
        c.setLineWidth(1.15)
        c.drawPath(p)
    for x, name in zip((47, 111, 175), "XYZ"):
        box(x, 53, name, 39, 38)
    # The slot labels have the same cyclic order in the diagram and tree.
    center = (317, 45)
    for x, y, name in ((259, 16, "X"), (317, 91, "Y"), (375, 16, "Z")):
        segment(center, (x, y))
        box(x, y, name, 30, 21)
    node(*center)
    label(326, 46, "v", size=12, color=TEAL)
    c.showPage()


def paths():
    c.setPageSize((400, 105))
    route = [(55, 53), (150, 53), (250, 53), (345, 53)]
    for i, (x, y, s) in enumerate([(14, 86, "2"), (14, 20, "3"),
                                   (150, 92, "q"), (250, 14, "r"),
                                   (386, 86, "3"), (386, 20, "5")]):
        segment(route[(0, 0, 1, 2, 3, 3)[i]], (x, y), MUTED)
        box(x, y, s, 21, 19)
    for a, b in zip(route, route[1:]):
        segment(a, b, TEAL, 2.8)
    for i, ((x, y), s) in enumerate(zip(route, "xuvy")):
        node(x, y)
        label(x, 64 if i == 2 else 33, s, color=TEAL)
    for x, value in ((82, "12"), (318, "96")):
        label(x, 63, value, "Times-Roman", 11.5)
    c.showPage()


if __name__ == "__main__":
    path = Path("tmp/pdfs")
    path.mkdir(parents=True, exist_ok=True)
    c = Canvas(str(path / "jones-figures.pdf"), invariant=1)
    c.setTitle("Conway trees and path weights")
    connector()
    paths()
    c.save()
