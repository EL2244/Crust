"""Draws the cost of the overlap attack against the share of fixed coordinates: figures/cost.svg and tex/fig-cost.tex.

    python3 figures.py        (needs matplotlib)

The costs are those of attack/estimates.py. The labels of the svg are set in the font Inter if it is installed.
"""
import sys
from pathlib import Path

import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'attack'))
from estimates import N, ell, k, least, luck

ASSUMED = 350
RED, BLUE = '#d55e00', '#0072b2'  # bob and alice in tex/macros.tex
share = lambda fixed: 100 * fixed / N
cost = lambda fixed: luck(N, k, fixed) / 2

FIXED = range(3170, 5400, 10)
FREE = least(FIXED, lambda x: cost(x) <= .5)  # from here on, one trial usually succeeds
(LEFT, RIGHT), (BOTTOM, TOP) = (20, 33), (-10, 1050)
PROBLEM = (21, cost(ell), f'The problem behind eKEM: {share(ell):.0f}% fixed, {int(cost(ell))} bits')
PROOF = (32.9, ASSUMED + 15, f'What the proof assumes: {ASSUMED} bits')
ATTACK = (23.1, 610, 'The overlap attack')
TRIAL, TIP = (share(FREE), 120, 'one trial'), (share(FREE), 8)
XLABEL = 'Share of the coordinates that are fixed (length {}, rate 2/5)'
YLABEL = 'Cost for a quantum attacker (bits)'


def cost_figure():
    fig, ax = plt.subplots(figsize=(6.8, 3.5))
    ax.plot([share(x) for x in FIXED], [cost(x) for x in FIXED], color=RED, lw=2)
    ax.axhline(ASSUMED, color=BLUE, lw=1.2, ls='--')
    ax.plot(share(ell), cost(ell), 'ko')
    ax.text(*PROBLEM, va='center')
    ax.text(*PROOF, color=BLUE, ha='right', va='bottom')
    ax.text(*ATTACK, color=RED)
    ax.annotate(TRIAL[2], TIP, TRIAL[:2], ha='center', va='center', arrowprops=dict(arrowstyle='->', lw=.8))
    ax.set(xlim=(LEFT, RIGHT), ylim=(BOTTOM, TOP), ylabel=YLABEL, xlabel=XLABEL.format(f'{N:,}'))
    ax.xaxis.set_major_formatter(PercentFormatter(decimals=0))
    ax.spines[['top', 'right']].set_visible(False)
    fig.tight_layout()
    return fig


def cost_tikz(width=11.5, height=5.5):
    """The same plot as TikZ text, with axes of the given size in centimetres."""
    def at(x, y):
        return f'({width * (x - LEFT) / (RIGHT - LEFT):.2f},{height * (y - BOTTOM) / (TOP - BOTTOM):.2f})'

    def node(style, x, y, text):
        return rf'\node[{style}] at {at(x, y)} {{{text}}};'.replace('%', r'\%')

    curve = '--'.join(at(share(x), cost(x)) for x in FIXED[::2])
    length = f'{N:,}'.replace(',', r'\,')
    lines = [
        r'\begin{tikzpicture}[font=\small,>=Stealth]',
        rf'\begin{{scope}}\clip {at(LEFT, BOTTOM)} rectangle {at(RIGHT, TOP)};',
        rf'\draw[bob,line width=1.5pt,line join=round] {curve};',
        r'\end{scope}',
        rf'\draw[alice,line width=.9pt,dashed] {at(LEFT, ASSUMED)}--{at(RIGHT, ASSUMED)};',
        rf'\fill {at(share(ell), cost(ell))} circle (2.4pt);',
        node('anchor=west,inner sep=0pt', *PROBLEM),
        node('alice,anchor=south east,inner sep=0pt', *PROOF),
        node('bob,anchor=base west,inner sep=0pt', *ATTACK),
        node('name=trial,inner sep=2pt', *TRIAL),
        rf'\draw[->,line width=.6pt,shorten >=1.5pt] (trial)--{at(*TIP)};',
        rf'\draw[line width=.6pt] {at(LEFT, TOP)}--{at(LEFT, BOTTOM)}--{at(RIGHT, BOTTOM)};',
    ]
    for x in range(LEFT, RIGHT, 2):
        lines.append(rf'\draw[line width=.6pt] {at(x, BOTTOM)}--+(0,-.09) node[below,inner sep=2pt] {{${x}\%$}};')
    for y in range(0, TOP, 200):
        lines.append(rf'\draw[line width=.6pt] {at(LEFT, y)}--+(-.09,0) node[left,inner sep=2pt] {{${y}$}};')
    lines += [
        node('below=.62cm,inner sep=0pt', (LEFT + RIGHT) / 2, BOTTOM, XLABEL.format(f'${length}$')),
        node('xshift=-1.05cm,rotate=90,anchor=south,inner sep=0pt', LEFT, (BOTTOM + TOP) / 2, YLABEL),
        r'\end{tikzpicture}',
    ]
    return '\n'.join(lines) + '\n'


plt.rcParams.update({'font.family': 'sans-serif', 'font.sans-serif': ['Inter', 'DejaVu Sans'], 'svg.hashsalt': 'cost'})
cost_figure().savefig(HERE.parent / 'figures' / 'cost.svg', metadata={'Date': None})
(HERE.parent / 'tex' / 'fig-cost.tex').write_text(cost_tikz())
