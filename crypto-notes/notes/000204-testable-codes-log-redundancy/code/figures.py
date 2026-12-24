"""Write the figures labels and strips, as svg for the README and TikZ for the paper."""

from math import cos, pi, sin
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import to_hex, to_rgb
from matplotlib.patches import Polygon, Rectangle

NOTE = Path(__file__).resolve().parent.parent
BLUE, PALE_BLUE = "#1f4e9c", "#d5e2f7"
ORANGE, PALE_ORANGE = "#d9730d", "#fdebd3"
RED = "#b02a37"
NAMES = {BLUE: "figblue", PALE_BLUE: "figpaleblue", ORANGE: "figorange",
         PALE_ORANGE: "figpaleorange", RED: "figred"}
TEXT_WIDTH = 162.56  # of the paper, in millimetres
FONTS = {13: r"\small", 11: r"\footnotesize"}

plt.rcParams.update({"font.family": "STIXGeneral", "font.size": 13,
                     "svg.hashsalt": "figures"})


def tikz_colour(colour):
    """The TikZ name of a colour of the palette or of a grey."""
    if to_hex(colour) in NAMES:
        return NAMES[to_hex(colour)]
    return f"black!{round(100 * (1 - to_rgb(colour)[0]))}"


def tikz(fig, width):
    """The shapes, lines and text of a figure as a TikZ picture.

    The picture is scaled to the given fraction of the text width, and its
    coordinates are in millimetres.
    """
    box = fig.get_tightbbox().padded(plt.rcParams["savefig.pad_inches"])
    scale = width * TEXT_WIDTH / box.width  # millimetres per inch of the figure
    styles, lines = {}, []

    def path(points, transform):
        inches = transform.transform(points) / fig.dpi - box.p0
        return "--".join(f"({x:.2f},{y:.2f})" for x, y in inches * scale)

    def style(*options):
        return styles.setdefault(",".join(options), f"s{len(styles)}")

    def stroke(colour, points):
        return f"draw={tikz_colour(colour)},line width={points * scale / 72:.2f}mm"

    for ax in fig.axes:
        for item in sorted([*ax.patches, *ax.lines, *ax.texts], key=lambda a: a.zorder):
            if item in ax.patches:
                options = [stroke(item.get_edgecolor(), item.get_linewidth())]
                if item.get_fill():
                    options.append(f"fill={tikz_colour(item.get_facecolor())}")
                corners = path(item.get_path().vertices[:-1], item.get_transform())
                lines.append(rf"\path[{style(*options)}] {corners}--cycle;")
            elif item in ax.lines:
                cap = "round" if item.get_solid_capstyle() == "round" else "rect"
                name = style(stroke(item.get_color(), item.get_linewidth()),
                             f"line cap={cap}")
                lines.append(rf"\path[{name}] {path(item.get_xydata(), ax.transData)};")
            else:
                text = item.get_text()
                if text.isdigit():
                    bold = item.get_fontweight() == "bold"
                    text = rf"$\mathbf{{{text}}}$" if bold else f"${text}$"
                anchor = {"left": "west", "right": "east"}.get(item.get_ha(), "center")
                name = style(f"text={tikz_colour(item.get_color())}", f"anchor={anchor}",
                             f"font={FONTS[item.get_fontsize()]}")
                place = path([item.get_position()], ax.transData)
                lines.append(rf"\node[{name}] at {place} {{{text}}};")

    options = "".join(f",\n  {name}/.style={{{value}}}" for value, name in styles.items())
    used = [c for c, name in NAMES.items() if any(name in value for value in styles)]
    return "\n".join([
        "% Written by code/figures.py.",
        rf"\begin{{tikzpicture}}[x=1mm,y=1mm,inner sep=0pt{options}]",
        *(rf"\definecolor{{{NAMES[c]}}}{{HTML}}{{{c[1:].upper()}}}" for c in used),
        rf"\path (0,0) rectangle ({box.width * scale:.2f},{box.height * scale:.2f});",
        *lines,
        r"\end{tikzpicture}%",
        ""])


def save(fig, name, width):
    fig.savefig(NOTE / "figures" / f"{name}.svg", bbox_inches="tight",
                metadata={"Creator": None, "Date": None})
    (NOTE / "tex" / f"fig-{name}.tex").write_text(tikz(fig, width))
    plt.close(fig)


def label(position):
    """Encode a 4-bit position in the extended Hamming code of length 8.

    The position gives an affine function of three bits: its top bit is the
    constant term and its low bits are the coefficients. The label lists the
    eight values of that function.
    """
    constant, linear = position >> 3, position & 7
    return [(constant + bin(linear & row).count("1")) % 2 for row in range(8)]


def labels():
    """A word of 16 bits over its labels, with one window and one check."""
    word = [1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1]
    window, selected = (2, 3, 4), (2, 3)
    code = [label(x) for x in range(16)]
    read = [x for x in range(16) if all(code[x][row] for row in selected)]

    distance = min(sum(a != b for a, b in zip(u, v))
                   for u in code for v in code if u != v)
    assert distance == 4
    assert len(read) == 4 and sum(word[x] for x in read) % 2 == 0

    # Position x is the column at x, and row r of the labels is at height -r.
    fig, ax = plt.subplots(figsize=(7.6, 3.6))
    marked = {"color": BLUE, "weight": "bold"}
    ax.add_patch(Rectangle((-0.6, -4.5), 16.2, 3, fc=PALE_ORANGE, ec=ORANGE, lw=1.3))
    for x in range(16):
        colour, width = (BLUE, 1.2) if x in read else ("0.75", 0.6)
        if x in read:
            ax.add_patch(Rectangle((x - 0.3, -3.45), 0.6, 1.85,
                                   fc=PALE_BLUE, ec=BLUE, lw=1.2))
        ax.add_patch(Rectangle((x - 0.4, -7.5), 0.8, 8, fill=False, ec=colour, lw=width))
        ax.add_patch(Rectangle((x - 0.5, 1.2), 1, 1.2, ec="0.2", lw=0.9,
                               fc=PALE_BLUE if x in read else "white"))
        ax.plot([x, x], [0.5, 1.2], color=colour, lw=width)
        ax.text(x, 1.75, word[x], ha="center", va="center",
                **(marked if x in read else {}))
        for row, bit in enumerate(code[x]):
            plain = {"color": "black" if row in window else "0.45"}
            ax.text(x, -row - 0.05, bit, ha="center", va="center", fontsize=11,
                    **(marked if x in read and row in selected else plain))
    ax.text(-0.9, 1.75, "word", ha="right", va="center")
    ax.text(-0.9, -3.5, "labels", ha="right", va="center")
    ax.text(15.9, -3, "a window", ha="left", va="center", color=ORANGE)
    ax.text(7.5, 3.15, "one check: the four shaded bits of the word must have even parity",
            ha="center", va="center", color=BLUE)
    ax.set(xlim=(-2.6, 18.3), ylim=(-7.7, 3.7))
    ax.axis("off")
    save(fig, "labels", 0.78)


SEGMENTS, WINDOWS = 120, 12
VIEW = pi / 6       # elevation of the camera
HALF_WIDTH = 0.2    # of the strip, on a loop of radius 1
TWIST = 0.95        # the half twist occupies this angle on each side of the front


def edges(t, twisted):
    """The two edge points of the strip at angle t from the back, on the page."""
    u = min(max((t - pi + TWIST) / (2 * TWIST), 0), 1)
    turn = pi * u * u * (3 - 2 * u) if twisted else 0
    # The outward part is narrowed so that the crossing at the front stays slim.
    up, out = HALF_WIDTH * cos(turn), 0.55 * HALF_WIDTH * sin(turn)
    return [((1 + s * out) * sin(t),
             (1 + s * out) * cos(t) * sin(VIEW) + s * up * cos(VIEW)) for s in (1, -1)]


def strips():
    """A plain loop of windows and a loop with a half twist."""
    fig, axes = plt.subplots(1, 2, figsize=(8, 2.7), gridspec_kw={"wspace": 0.05})
    per_window = SEGMENTS // WINDOWS
    back_to_front = [k for j in range(SEGMENTS // 2) for k in (j, SEGMENTS - 1 - j)]
    panels = ((False, (BLUE, RED), "two edges: two labels"),
              (True, (BLUE, BLUE), "one edge: the fragments form no labels"))
    for ax, (twisted, colours, caption) in zip(axes, panels):
        for depth, k in enumerate(back_to_front):
            start, end = (edges(2 * pi * j / SEGMENTS, twisted) for j in (k, k + 1))
            window = (k + per_window // 2) // per_window % WINDOWS
            fill = PALE_ORANGE if window == 0 else "0.84" if window % 2 else "0.93"
            ax.add_patch(Polygon([start[0], end[0], end[1], start[1]],
                                 fc=fill, ec=fill, lw=0.4, zorder=depth))
            # Edges lie above the faces next to them and below those far in front.
            for a, b, colour in zip(start, end, colours):
                ax.plot(*zip(a, b), color=colour, lw=2.2, solid_capstyle="round",
                        zorder=depth + 6.5)
        ax.text(0, 0.82, "a window", ha="center", va="center", color=ORANGE)
        ax.text(0, -0.92, caption, ha="center", va="center")
        ax.set(xlim=(-1.25, 1.25), ylim=(-1, 0.95), aspect="equal")
        ax.axis("off")
    save(fig, "strips", 0.82)


if __name__ == "__main__":
    labels()
    strips()
