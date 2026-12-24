"""Draws the two figures of the note, each as ../figures/NAME.svg and ../tex/fig-NAME.tex.

Each figure is described once, by calls on a canvas. One canvas draws with matplotlib for the
svg file, and the other writes TikZ text for the paper.
The program also prints the numbers of the example with 100 variables.
The labels of the svg files are set in the font Inter if it is installed.
"""
from fractions import Fraction
from math import comb
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import to_rgb
from matplotlib.patches import Rectangle

NOTE = Path(__file__).resolve().parent.parent
ORANGE, GREY, DARK = '#d9730d', '#d5d9de', '#27364b'
ROW, COLUMN = '#9cc7e8', '#f5c68a'
EDGE, GUIDE = '#777777', '#555555'

P = 100             # the number of variables
KEPT = 20           # terms with at most this many derivatives are kept
LOW, HIGH = 40, 60  # the middle degrees, between which a longer jump does not fit
assert HIGH - LOW == KEPT


def share(degrees):
    """The share of the 2^P monomials whose degree is among the given ones."""
    return Fraction(sum(comb(P, d) for d in degrees), 2**P)


MIDDLE = share(range(LOW, HIGH + 1))
BELOW = share(range(LOW))
ABOVE = share(range(HIGH + 1, P + 1))


class Svg:
    """Draws with matplotlib."""

    def __init__(self, inches):
        self.figure, self.axes = plt.subplots(figsize=inches)

    def bars(self, xs, heights, width, colours):
        self.axes.bar(xs, heights, width=width, color=colours)

    def cell(self, x, y, colour):
        self.axes.add_patch(
            Rectangle((x, y), 1, 1, facecolor=colour, edgecolor=EDGE, linewidth=.5))

    def dotted(self, x, top):
        self.axes.plot([x, x], [0, top], ':', color=GUIDE, linewidth=.8)

    def dot(self, x, y):
        self.axes.plot(x, y, 'o', color=DARK, markersize=4)

    def thick_arrow(self, start, end):
        self.axes.annotate('', end, start, arrowprops=dict(
            arrowstyle='-|>', color=DARK, linewidth=1.2, shrinkA=0, shrinkB=0))

    def thin_arrow(self, start, end):
        self.axes.annotate('', end, start, arrowprops=dict(arrowstyle='->', linewidth=.7))

    def text(self, x, y, words, ha, va):
        self.axes.text(x, y, words, ha=ha, va=va)

    def x_axis(self, xlim, ylim, ticks, label):
        self.axes.set(xlim=xlim, ylim=ylim, xticks=ticks, yticks=[], xlabel=label)
        self.axes.spines[['left', 'right', 'top']].set_visible(False)

    def no_axes(self, xlim, ylim):
        self.axes.set(xlim=xlim, ylim=ylim, aspect='equal')
        self.axes.axis('off')

    def save(self, name):
        self.figure.savefig(NOTE / 'figures' / f'{name}.svg', bbox_inches='tight',
                            metadata={'Creator': None, 'Date': None})


class Tikz:
    """Writes TikZ text. One unit of the figure is x_cm wide and y_cm high."""

    def __init__(self, x_cm, y_cm):
        self.x_cm, self.y_cm = x_cm, y_cm
        self.lines = []

    def point(self, x, y):
        return f'({x * self.x_cm:.2f},{y * self.y_cm:.2f})'

    @staticmethod
    def colour(colour):
        red, green, blue = (round(255 * c) for c in to_rgb(colour))
        return f'{{rgb,255:red,{red};green,{green};blue,{blue}}}'

    def bars(self, xs, heights, width, colours):
        for x, height, colour in zip(xs, heights, colours):
            if round(height * self.y_cm, 2) > 0:
                self.lines.append(
                    rf'\fill[fill={self.colour(colour)}] {self.point(x - width / 2, 0)}'
                    rf' rectangle {self.point(x + width / 2, height)};')

    def cell(self, x, y, colour):
        self.lines.append(
            rf'\draw[draw={self.colour(EDGE)},fill={self.colour(colour)},line width=.5pt]'
            rf' {self.point(x, y)} rectangle {self.point(x + 1, y + 1)};')

    def dotted(self, x, top):
        self.lines.append(
            rf'\draw[draw={self.colour(GUIDE)},line width=.7pt,densely dotted]'
            rf' {self.point(x, 0)} -- {self.point(x, top)};')

    def dot(self, x, y):
        self.lines.append(rf'\fill[fill={self.colour(DARK)}] {self.point(x, y)} circle (2pt);')

    def thick_arrow(self, start, end):
        self.lines.append(
            rf'\draw[color={self.colour(DARK)},line width=1.1pt,-{{Latex[length=5pt,width=4.5pt]}}]'
            rf' {self.point(*start)} -- {self.point(*end)};')

    def thin_arrow(self, start, end):
        self.lines.append(
            r'\draw[line width=.7pt,shorten <=2pt,shorten >=2pt,'
            r'-{Straight Barb[length=3.5pt,width=4pt]}]'
            rf' {self.point(*start)} -- {self.point(*end)};')

    def text(self, x, y, words, ha, va):
        anchor = ' '.join(filter(None, ({'bottom': 'south', 'top': 'north'}.get(va),
                                        {'left': 'west', 'right': 'east'}.get(ha)))) or 'center'
        words = words.replace('%', r'\%').replace('\n', r'\\')
        self.lines.append(rf'\node[anchor={anchor},align={ha}] at {self.point(x, y)} {{{words}}};')

    def x_axis(self, xlim, ylim, ticks, label):
        self.no_axes(xlim, ylim)
        self.lines.append(
            rf'\draw[line width=.7pt] {self.point(xlim[0], 0)} -- {self.point(xlim[1], 0)};')
        for x in ticks:
            self.lines.append(rf'\draw[line width=.7pt] {self.point(x, 0)} -- +(0,-3pt)'
                              rf' node[below=1pt] {{{x}}};')
        self.lines.append(rf'\node[below=17pt] at {self.point(sum(xlim) / 2, 0)} {{{label}}};')

    def no_axes(self, xlim, ylim):
        self.lines.append(
            rf'\path {self.point(xlim[0], ylim[0])} rectangle {self.point(xlim[1], ylim[1])};')

    def save(self, name):
        lines = [r'\begin{tikzpicture}[font=\small,inner xsep=0pt,inner ysep=1.5pt]',
                 *self.lines, r'\end{tikzpicture}']
        (NOTE / 'tex' / f'fig-{name}.tex').write_text('\n'.join(lines) + '\n')


def degrees(canvas):
    shown = range(28, 73)
    canvas.bars(shown, [comb(P, d) / comb(P, P // 2) for d in shown], .85,
                [GREY if LOW <= d <= HIGH else ORANGE for d in shown])
    for x in LOW - .5, HIGH + .5:
        canvas.dotted(x, 1.62)
    jump = KEPT + 1
    for start, y, label in (66, 1.46, 53), (56, 1.14, 50):
        canvas.dot(start, y)
        canvas.thick_arrow((start, y), (start - jump, y))
        canvas.text(label, y + .03, f'{jump} derivatives', 'center', 'bottom')
    canvas.text(50, .3, f'{float(MIDDLE):.0%} of the\nmonomials', 'center', 'center')
    canvas.text(34.5, .16, f'{float(BELOW):.0%}', 'center', 'bottom')
    canvas.text(65.5, .16, f'{float(ABOVE):.0%}', 'center', 'bottom')
    canvas.x_axis((28, 72), (0, 1.7), range(30, 71, 10), f'degree of a monomial in {P} variables')


def array(canvas):
    side, rows, columns = 8, (1, 5), (2, 6)
    for i in range(side):
        for j in range(side):
            canvas.cell(j, i, DARK if i in rows and j in columns else
                        ROW if i in rows else COLUMN if j in columns else 'white')
        canvas.cell(i, 8.7, ROW)
        canvas.cell(8.7, i, COLUMN)
    for i in rows:
        canvas.thin_arrow((-1.6, 3.5), (-.1, i + .5))
    canvas.text(-1.8, 3.5, "Alice's\nsecret rows", 'right', 'center')
    for j in columns:
        canvas.thin_arrow((j + .5, -1), (j + .5, -.1))
    canvas.text(4.5, -1.1, "Bob's secret columns", 'center', 'bottom')
    canvas.text(-.4, 9.2, 'the sum of her rows', 'right', 'center')
    canvas.text(10.1, 4, 'the sum of\nhis columns', 'left', 'center')
    canvas.no_axes((-9, 16), (10, -2.2))


plt.rcParams.update({'font.family': ['Inter', 'DejaVu Sans'], 'svg.hashsalt': 'xor'})
for draw, inches, x_cm, y_cm in (degrees, (6.4, 2.5), .26, 2.6), (array, (6.4, 2.7), .45, -.45):
    for canvas in Svg(inches), Tikz(x_cm, y_cm):
        draw(canvas)
        canvas.save(draw.__name__)

print(f'monomials of degree {LOW} to {HIGH}: {float(MIDDLE):.2%}')
print(f'monomials of degree below {LOW}: {float(BELOW):.2%}')
print(f'monomials of degree above {HIGH}: {float(ABOVE):.2%}')
print(f'bound on the relative rank of the dropped terms: {float(BELOW + ABOVE):.2%}')
print(f'share of the terms kept: {float(share(range(KEPT + 1))):.2e}')
