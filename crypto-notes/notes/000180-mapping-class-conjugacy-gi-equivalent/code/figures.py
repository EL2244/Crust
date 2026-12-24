"""Write the figures of the paper as TikZ pictures, tex/fig-*.tex.

fig-hexagon.tex is the grid of two foliations near a three-pronged singular point.
Near such a point z = 0 the coordinate w = z^(3/2) straightens both foliations:
the horizontal leaves are Im w = constant and the vertical ones Re w = constant.
Turning z by 60 degrees multiplies w by i, so it exchanges the two kinds of leaf.
The six leaves nearest the point bound the hexagon.

The other figures are converted from the drawings figures/*.svg.
"""
import cmath
import math
import re
import xml.etree.ElementTree as ET
from pathlib import Path

NOTE = Path(__file__).resolve().parent.parent

HEIGHTS = (0.4, 1.0, 1.6)  # distances of the leaves from the point, measured in w
REACH = 2.3  # half the length of each leaf, measured in w
HORIZONTAL = {"stroke": "#0072b2", "stroke-width": "1.6", "stroke-linecap": "square"}
VERTICAL = {"stroke": "#d55e00", "stroke-width": "1.6", "stroke-dasharray": "6.4,2.4"}

# The width of each drawing in the paper, as a fraction of the width of the text.
DRAWINGS = {"graph-to-surface": 0.72, "two-gluings": 0.75, "two-graphs": 0.75}

TOLERANCE = 0.03  # how far thinning may move a curve, in units of the drawing
DROP = 1.5  # how far a baseline moves down, since the paper's type is taller than the drawing's
SVG = "{http://www.w3.org/2000/svg}"
HREF = "{http://www.w3.org/1999/xlink}href"


# TikZ output. Points are complex numbers x + iy with y pointing down, as in svg,
# and styles are dictionaries of svg properties. One unit is \unitlength.


def number(x):
    return f"{round(x, 2) + 0:.2f}".rstrip("0").rstrip(".")


def point(p):
    return f"({number(p.real)},{number(p.imag)})"


def colour(code):
    red, green, blue = (int(code[i : i + 2], 16) for i in (1, 3, 5))
    return f"{{rgb,255:red,{red};green,{green};blue,{blue}}}"


def options(style):
    result = []
    if style.get("fill", "none") != "none":
        result.append("fill=" + colour(style["fill"]))
    if style.get("stroke", "none") != "none":
        result.append("draw=" + colour(style["stroke"]))
        result.append(f"line width={style.get('stroke-width', '1')}\\unitlength")
        if "stroke-linecap" in style:
            result.append("line cap=" + style["stroke-linecap"].replace("square", "rect"))
        if "stroke-linejoin" in style:
            result.append("line join=" + style["stroke-linejoin"])
        if "stroke-dasharray" in style:
            on, off = style["stroke-dasharray"].split(",")
            result.append(f"dash pattern=on {on}\\unitlength off {off}\\unitlength")
    return ",".join(result)


def thin(points):
    """Drop the points that lie within TOLERANCE of the polygon through the others."""
    if len(points) < 3:
        return points
    first, chord = points[0], points[-1] - points[0]

    def distance(p):
        t = ((p - first) / chord).real if chord else 0
        return round(abs(p - first - min(max(t, 0), 1) * chord), 6)

    far = max(range(1, len(points) - 1), key=lambda i: distance(points[i]))
    if distance(points[far]) <= TOLERANCE:
        return [first, points[-1]]
    return thin(points[: far + 1])[:-1] + thin(points[far:])


def polyline(points):
    return " -- ".join(point(p) for p in thin(points))


def draw(style, path):
    """One path, broken into lines of eight segments."""
    parts = path.split(" -- ")
    lines = (" -- ".join(parts[i : i + 8]) for i in range(0, len(parts), 8))
    return f"\\path[{options(style)}]\n  " + " --\n  ".join(lines) + ";"


def write(name, fraction, size, body):
    """A picture with the frame from 0 to size, as wide as the given fraction of the text."""
    lines = [
        "% Written by code/figures.py.",
        f"\\setlength\\unitlength{{\\dimexpr{fraction}\\textwidth/{number(size.real)}\\relax}}%",
        "\\begin{tikzpicture}[x=\\unitlength,y=-\\unitlength,line join=round,font=\\footnotesize]",
        f"\\useasboundingbox (0,0) rectangle {point(size)};",
        *body,
        "\\end{tikzpicture}%",
    ]
    (NOTE / "tex" / f"fig-{name}.tex").write_text("\n".join(lines) + "\n")
    print(f"wrote tex/fig-{name}.tex")


# The hexagon.


def leaf(k, height, reach, samples=200):
    """Points z on the leaf at the given height, the k-th of six counted from the top."""
    turn = cmath.exp(1j * math.pi * (1 / 6 + k / 3))
    steps = (reach * (1 - 2 * i / (samples - 1)) for i in range(samples))
    return [complex(x, height) ** (2 / 3) * turn for x in steps]


def hexagon():
    frame = 8.4 + 4.6j  # the part of the z-plane that is shown, centred at the point
    scale = 432 / frame.real  # units of the drawing for each unit of z

    def place(points):
        return [scale * (frame / 2 + z.conjugate()) for z in points]

    # The innermost leaves meet where |Re w| = |Im w|.
    inner = HEIGHTS[0]
    border = [z for k in range(6) for z in leaf(k, inner, inner)]
    body = [draw({"fill": "#e4e8ec"}, polyline(place(border)) + " -- cycle")]
    for k in range(6):
        for h in HEIGHTS:
            style = VERTICAL if k % 2 else HORIZONTAL
            body.append(draw(style, polyline(place(leaf(k, h, REACH)))))
    centre = point(scale * frame / 2)
    body.append(draw({"fill": "#ffffff", "stroke": "#222222"}, centre + " circle[radius=3]"))
    write("hexagon", 0.58, scale * frame, body)


# The drawings. They use absolute path commands M, L, Q, C and z, copies of
# paths moved by <use>, and horizontal text centred on its baseline.


def convert(data, shift):
    """The svg path data as a TikZ path, moved by shift."""
    path, run = "", []  # run holds the straight segments not yet written
    for command, arguments in re.findall(r"([A-Za-z])([^A-Za-z]*)", data):
        values = [float(v) for v in arguments.split()]
        points = [complex(x, y) + shift for x, y in zip(values[::2], values[1::2])]
        if command == "L":
            run += points
            continue
        current = run[-1] if run else None
        path += polyline(run)[len(point(run[0])) :] if run else ""
        if command == "M":
            path += " " + point(points[0])
        elif command == "z":
            path += " -- cycle"
        elif command in "QC":
            if command == "Q":
                control, end = points
                points = [current + (control - current) * 2 / 3, end + (control - end) * 2 / 3, end]
            path += " .. controls {} and {} .. {}".format(*map(point, points))
        else:
            raise ValueError("unsupported path command " + command)
        run = points[-1:]
    path += polyline(run)[len(point(run[0])) :] if run else ""
    return path.strip()


def style_of(element):
    style = {"fill": "#000000"}
    for item in element.get("style").split(";"):
        key, value = item.split(":")
        style[key.strip()] = value.strip()
    return style


def elements(group, shapes):
    for element in group:
        tag = element.tag.removeprefix(SVG)
        if tag == "g":
            yield from elements(element, shapes)
        elif tag == "path":
            yield draw(style_of(element), convert(element.get("d"), 0))
        elif tag == "use":
            shift = complex(float(element.get("x")), float(element.get("y")))
            yield draw(style_of(element), convert(shapes[element.get(HREF)], shift))
        elif tag == "text":
            at = complex(float(element.get("x")), float(element.get("y")) + DROP)
            text = f"${element.text}$" if element.text.isdigit() else element.text
            fill = colour(style_of(element)["fill"])
            yield f"\\node[anchor=base,text={fill}] at {point(at)} {{{text}}};"


def drawing(name, fraction):
    root = ET.parse(NOTE / "figures" / f"{name}.svg").getroot()
    width, height = map(float, root.get("viewBox").split()[2:])
    shapes = {"#" + p.get("id"): p.get("d") for p in root.iter(SVG + "path") if p.get("id")}
    body = list(elements(root, shapes))[1:]  # the first element is the white background
    write(name, fraction, complex(width, height), body)


if __name__ == "__main__":
    hexagon()
    for name, fraction in DRAWINGS.items():
        drawing(name, fraction)
