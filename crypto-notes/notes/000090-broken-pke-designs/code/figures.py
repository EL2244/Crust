#!/usr/bin/env python3
"""Draw the submissions by name, colored by outcome: SVG for the README, TikZ for the paper."""
from pathlib import Path

import matplotlib
from matplotlib.figure import Figure
from matplotlib.font_manager import FontProperties, findSystemFonts
from matplotlib.patches import FancyBboxPatch
from matplotlib.textpath import TextPath

from counts import SUBMISSIONS, count, grade, special

NOTE = Path(__file__).resolve().parent.parent
matplotlib.rcParams.update({"svg.hashsalt": "submissions"})

# The outcomes in the order drawn, with the fill, the text color and the legend.
STYLE = {"broken": ("#a5300f", "white", "broken"),
         "weakened": ("#f6c667", "black", "weakened"),
         "none": ("#e4ebf2", "black", "neither")}

SHORT_NAMES = {
    "CRYSTALS-Dilithium": "Dilithium", "CRYSTALS-Kyber": "Kyber", "Ding Key Exchange": "Ding",
    "EHTv3 / EHTv4": "EHT", "EMBLEM and R.EMBLEM": "EMBLEM", "eMLE-Sig 2.0": "eMLE-Sig",
    "KCL (OKCN/AKCN/CNKE)": "KCL", "Lizard / RLizard": "Lizard", "Mersenne-756839": "Mersenne",
    "NTRU-HRSS-KEM": "NTRU-HRSS", "Post-quantum RSA-Encryption": "pqRSA encryption",
    "Post-quantum RSA-Signature": "pqRSA signature", "Xifrat1-Sign.I": "Xifrat1-Sign",
}

FLAW = "had a repairable flaw in the protocol"

# Lengths are in points, with y measured down from the top.
MARGIN, HEIGHT, PADDING, GAP = 6, 13, 3.5, 2.5


def font(style, size):
    """Inter if it is installed as TrueType, and otherwise the default font."""
    files = sorted(f for f in findSystemFonts() if Path(f).name == f"Inter-{style}.ttf")
    if files:
        return FontProperties(fname=files[0], size=size)
    return FontProperties(weight=style.lower(), size=size)


SMALL, HEADING = font("Regular", 8), font("Bold", 10)


def label(d):
    return SHORT_NAMES.get(d["name"], d["name"]) + ("*" if d["flaw"] else "")


def title(heading, designs):
    return "{}: {} of {} broken".format(heading, *count(designs))


def ordered(designs):
    return sorted(designs, key=lambda d: (list(STYLE).index(d["outcome"]), label(d).lower()))


def box_width(text):
    return TextPath((0, 0), text, prop=SMALL).get_extents().x1 + 2 * PADDING


def draw_svg(groups, width, path):
    """One block of boxes for each (heading, designs), and a legend below."""
    figure = Figure()
    ax = figure.add_axes([0, 0, 1, 1])

    def box(x, y, text, outcome):
        fill, color, _ = STYLE[outcome]
        w = box_width(text)
        ax.add_patch(FancyBboxPatch((x, y), w, HEIGHT, boxstyle="round,pad=0,rounding_size=2.5",
                                    facecolor=fill, linewidth=0))
        ax.text(x + w / 2, y + 9.4, text, fontproperties=SMALL, color=color, ha="center")
        return x + w

    y = 0
    for heading, designs in groups:
        ax.text(MARGIN, y + 15, title(heading, designs), fontproperties=HEADING)
        x, y = MARGIN, y + 21
        for d in ordered(designs):
            if x + box_width(label(d)) > width - MARGIN:
                x, y = MARGIN, y + HEIGHT + GAP
            x = box(x, y, label(d), d["outcome"]) + GAP
        y += HEIGHT + GAP + 3

    ax.plot([MARGIN, width - MARGIN], [y + 4, y + 4], color="#999999", linewidth=0.5)
    x, y = MARGIN, y + 10
    for outcome, (_, _, legend) in STYLE.items():
        x = box(x, y, legend, outcome) + 2 * GAP
    ax.text(x + 8, y + 9.4, f"* {FLAW}", fontproperties=SMALL)

    height = y + HEIGHT + 5
    figure.set_size_inches(width / 72, height / 72)
    ax.set(xlim=(0, width), ylim=(height, 0))
    ax.axis("off")
    figure.savefig(path, metadata={"Date": None})


def draw_tikz(groups, path):
    """The same blocks and legend. Each block is a paragraph of boxes, and TeX breaks the rows."""
    def box(text, outcome):
        for c in "&_#%$":
            text = text.replace(c, "\\" + c)
        return rf"\submission{{{outcome}}}{{{text}}}"

    lines = [
        "% Written by code/figures.py.",
        rf"\begin{{minipage}}{{\dimexpr\textwidth-{2 * MARGIN}pt}}",
        rf"\sffamily\fontsize{{8.5}}{{{HEIGHT + GAP}}}\selectfont\raggedright",
        rf"\spaceskip={GAP}pt",
    ]
    for outcome, (fill, _, _) in STYLE.items():
        lines.append(rf"\definecolor{{{outcome}fill}}{{HTML}}{{{fill[1:].upper()}}}%")
    for outcome, (_, color, _) in STYLE.items():
        lines.append(rf"\tikzset{{{outcome}/.style={{fill={outcome}fill,text={color}}}}}%")
    lines.append(
        rf"\newcommand{{\submission}}[2]{{\tikz[baseline]\node[#1,anchor=base,rounded corners=2.5pt,"
        rf"inner xsep={PADDING}pt,inner ysep=0pt,outer sep=0pt,text height=9.4pt,"
        rf"text depth={HEIGHT - 9.4:.1f}pt]{{\spaceskip=0pt\relax#2}};}}%")
    for heading, designs in groups:
        lines.append(rf"{{\spaceskip=0pt\fontsize{{10}}{{18}}\bfseries {title(heading, designs)}\par}}")
        lines += [box(label(d), d["outcome"]) for d in ordered(designs)]
        lines.append(r"\par\vspace{6pt}")
    lines.append(r"{\color{black!40}\vspace{4pt}\hrule height 0.5pt\vspace{6pt}}")
    lines += [box(legend, outcome) + rf"\hspace{{{GAP}pt}}" for outcome, (_, _, legend) in STYLE.items()]
    lines.append(rf"\hspace{{8pt}}\mbox{{\spaceskip=0pt* {FLAW}}}")
    lines.append(r"\par\vspace{5pt}")
    lines.append(r"\end{minipage}")
    path.write_text("\n".join(lines) + "\n")


def main():
    draw_svg([("Special", [d for d in SUBMISSIONS if special(d)]),
              ("Generic", [d for d in SUBMISSIONS if not special(d)])],
             560, NOTE / "figures" / "submissions.svg")
    draw_tikz([(f"Grade {g} ({'special' if g >= 4 else 'generic'})",
                [d for d in SUBMISSIONS if grade(d) == g]) for g in range(1, 6)],
              NOTE / "tex" / "fig-submissions.tex")


if __name__ == "__main__":
    main()
