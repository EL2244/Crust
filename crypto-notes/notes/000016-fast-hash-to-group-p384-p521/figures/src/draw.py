"""What the figure scripts share: the drawing kit of note 000002, colours, a few shapes, and save()."""
import math
import sys
from pathlib import Path

NOTE = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(NOTE.parent / "000002-fast-p521-p384/figures/src"), str(NOTE / "code/reference"), str(NOTE / "bench")]
import kit  # noqa: E402
from kit import P, SVG  # noqa: E402

kit.MATH = "'Source Serif 4', 'STIX Two Text', Cambria, 'Times New Roman', 'Liberation Serif', serif"

INK, SUB, BLUE, ORANGE, GREEN = P["ink"], P["sub"], P["blue"], P["orange"], P["green"]


def arrow(s, a, b, colour, gap=0, w=2.4, dash=None, head=8, shift=0):
    """A straight arrow from a to b that stops gap short of both ends, moved sideways by shift."""
    d = math.dist(a, b)
    ux, uy = (b[0] - a[0]) / d, (b[1] - a[1]) / d
    at = lambda k, side=0: (a[0] + k * ux - (side + shift) * uy, a[1] + k * uy + (side + shift) * ux)
    s.line(*at(gap), *at(d - gap - head + 1), color=colour, w=w, dash=dash)
    s.poly([at(d - gap), at(d - gap - head, head / 2), at(d - gap - head, -head / 2)],
           color=colour, w=0.8, fill=colour, closed=True)


def abscissa(s, c, on_curve, r=10, label=None):
    """A value of x: a filled disc if g(x) is a square, a ring if not."""
    s.circle(*c, r, fill=INK if on_curve else "white", stroke=INK, sw=1.5)
    if label is not None:
        s.text(c[0], c[1] + 4.8, label, size=13.5, anchor="middle", bold=on_curve, color="white" if on_curve else INK)


def corners(x, y, side):
    """The corners of a triangle centred on x whose top is at y, clockwise from the lower left."""
    h = side * math.sqrt(3) / 2
    return [(x - side / 2, y + h), (x, y), (x + side / 2, y + h)]


def save(s, name):
    """Writes ../NAME.svg; with the argument --check, compares with the stored file instead."""
    path, svg = NOTE / "figures" / (name + ".svg"), s.render() + "\n"
    if "--check" not in sys.argv:
        path.write_text(svg, encoding="utf-8")
    elif not path.exists() or path.read_text(encoding="utf-8") != svg:
        sys.exit(f"{path.name} differs from what its script draws")
