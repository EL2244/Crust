"""Writes the figure of facets losing coin tosses, as figures/levels.svg and tex/fig-levels.tex."""

import random
from pathlib import Path

NOTE = Path(__file__).resolve().parent.parent
COLORS = {"pdink": "222222", "pdgrid": "D5D5D5", "pdred": "C01818", "pdbar": "555555",
          "pdleft": "D3DDF7", "pdright": "FBDDB8", "pdpath": "2A56B0"}

POWERS = 5   # both plots spend a total cost of d^5
LEVELS = 10  # r, the number of levels in the right plot
PATHS = 32   # sample paths in the right plot
SEED = 3

# Page coordinates, in svg pixels with y pointing down.
UNIT = 56               # width of one factor of d
TOP, BOTTOM = 52, 232   # ends of the vertical axis
LEFT, RIGHT = 72, 460   # origins of the two plots

svg, tex = [], []


def line(points, color="pdink", width=1.2, opacity=1):
    svg.append('<polyline points="%s" fill="none" stroke="#%s" stroke-width="%g" stroke-opacity="%g"/>'
               % (" ".join("%.1f,%.1f" % p for p in points), COLORS[color], width, opacity))
    # One svg pixel is 0.02 cm, or 0.569 pt, in the paper.
    tex.append(r"\draw[%s,line width=%.2fpt,opacity=%g] %s;"
               % (color, 0.569 * width, opacity, "--".join("(%.1f,%.1f)" % p for p in points)))


def box(x, y, w, h, color="pdpath"):
    svg.append('<rect x="%g" y="%g" width="%g" height="%g" fill="#%s"/>' % (x, y, w, h, COLORS[color]))
    tex.append(r"\fill[%s] (%g,%g) rectangle (%g,%g);" % (color, x, y, x + w, y + h))


def label(x, y, text, color="pdink", end=False, power=0):
    """Text centered or ending at x, followed by d^power if power > 0."""
    svg_text = tex_text = text
    if power:
        svg_text += '<tspan font-style="italic">d</tspan>' + ["", "²", "³", "⁴", "⁵"][power - 1]
        tex_text += "$d$" if power == 1 else "$d^%d$" % power
    svg.append('<text x="%g" y="%g" text-anchor="%s" fill="#%s">%s</text>'
               % (x, y, "end" if end else "middle", COLORS[color], svg_text))
    tex.append(r"\node[%s,inner sep=0pt,anchor=%s] at (%g,%g) {%s};"
               % (color, "base east" if end else "base", x, y, tex_text))


def axes(x0, title, top_label):
    middle = x0 + POWERS * UNIT / 2
    line([(x0, TOP), (x0, BOTTOM), (x0 + POWERS * UNIT + 14, BOTTOM)])
    label(middle, 22, title)
    for k in range(POWERS + 1):
        line([(x0 + k * UNIT, BOTTOM), (x0 + k * UNIT, BOTTOM + 5)])
        label(x0 + k * UNIT, 254, "" if k else "1", power=k)
    label(middle, 282, "cost so far, counting only powers of ", power=1)
    label(x0 - 8, 67, top_label, end=True)
    label(x0 - 8, 236, "gone", end=True)


def one_level():
    """A band 16 pixels thick stands for all facets. Half of what is left drops at each toss."""
    axes(LEFT, "One level: %d tosses" % POWERS, "present")
    y = 58
    for toss in range(1, POWERS + 1):
        x, lost = LEFT + toss * UNIT, 16 / 2**toss
        box(x - UNIT, y, UNIT, 2 * lost)
        box(x - lost, y, lost, BOTTOM - y)
        label(x - lost - 5, 150, "1/%d" % 2**toss, end=True)
    # The survivors are drawn thicker than their share, to be visible.
    box(x, y - 0.5, 14, 1.5, "pdred")
    label(x + 14, 50, "1/%d survive" % 2**POWERS, "pdred", end=True)


def many_levels():
    """Each path falls one level when it loses a fair toss. Returns the toss at which each is gone."""
    tosses = POWERS * LEVELS
    axes(RIGHT, "Ten levels: %d tosses" % tosses, "level %d" % LEVELS)
    rng = random.Random(SEED)
    last = []
    for _ in range(PATHS):
        shift = rng.uniform(-2, 2)  # keeps the paths from hiding one another
        level, y = LEVELS, 62 + shift
        points = [(RIGHT, y)]
        for toss in range(1, tosses + 1):
            if rng.random() < 0.5:
                x = RIGHT + toss * UNIT / LEVELS + shift
                points.append((x, y))
                level -= 1
                y = 62 + 17 * (LEVELS - level) + shift if level else BOTTOM
                points.append((x, y))
                if level == 0:
                    break
        assert level == 0, "a path survives"
        last.append(toss)
        line(points, "pdpath", 1, 0.5)
    label(RIGHT + POWERS * UNIT + 14, 50, "almost none survive", "pdred", end=True)
    return last


def main():
    one_level()
    last = many_levels()
    svg_head = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 770 300" width="770" height="300"'
                ' font-family="Helvetica, Arial, sans-serif" font-size="15">',
                '<rect width="770" height="300" fill="#fff"/>']
    tex_head = [r"\begin{tikzpicture}[x=0.02cm,y=-0.02cm,font=\footnotesize]"]
    tex_head += [r"\definecolor{%s}{HTML}{%s}" % c for c in COLORS.items()]
    for path, lines in [("figures/levels.svg", svg_head + svg + ["</svg>"]),
                        ("tex/fig-levels.tex", tex_head + tex + [r"\end{tikzpicture}"])]:
        (NOTE / path).write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("all %d paths are gone by toss %d of %d" % (PATHS, max(last), POWERS * LEVELS))


if __name__ == "__main__":
    main()
