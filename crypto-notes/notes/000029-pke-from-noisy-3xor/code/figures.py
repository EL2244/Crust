"""Simulates the coins of twelve equations: figures/coins.svg and tex/fig-coins.tex.

    python3 figures.py        (needs matplotlib)

The labels of the svg are set in the font Inter if it is installed.
"""
import random
from pathlib import Path

import matplotlib.pyplot as plt

NOTE = Path(__file__).resolve().parent.parent
COINS, SECRETS = 12, 60
RED, BLUE, GRAY = '#d55e00', '#0072b2', '#999999'
X_LABEL, Y_LABEL = 'Number of secrets used', 'Chance that the coin shows 1'
Y_LOW, Y_HIGH = -.02, 1.02
Y_TICKS = {0: '0', 1 / 4: '1/4', 1 / 2: '1/2', 3 / 4: '3/4', 1: '1'}


def tilt(one, value):
    """The chance of showing 1 after a coin with chance `one` is tilted toward the true value."""
    underdog = 1 if one <= 1 / 2 else 0
    p = min(one, 1 - one) * (3 / 2 if value == underdog else 1 / 2)
    return p if underdog == 1 else 1 - p


def walk(values):
    """The chances of showing 1 after 0, 1, 2, ... secrets."""
    chances = [1 / 2]
    for value in values:
        chances.append(tilt(chances[-1], value))
    return chances


def walks():
    """The chances of each coin, with true values drawn from a fixed seed."""
    rng = random.Random(1)
    return [walk([rng.randrange(2) for _ in range(SECRETS)]) for _ in range(COINS)]


def settles_on_one(chances):
    return chances[-1] > 1 / 2


def coins_figure():
    """The plot for the README."""
    fig, ax = plt.subplots(figsize=(7.2, 3))
    for chances in walks():
        ax.plot(chances, color=BLUE if settles_on_one(chances) else RED, lw=1.1, alpha=.8)
    ax.axhline(1 / 2, color=GRAY, lw=.6, ls='--', zorder=0)
    ax.set(xlim=(0, SECRETS), ylim=(Y_LOW, Y_HIGH), xlabel=X_LABEL, ylabel=Y_LABEL)
    ax.set_yticks(list(Y_TICKS), list(Y_TICKS.values()))
    ax.spines[['top', 'right']].set_visible(False)
    fig.tight_layout()
    return fig


def coins_tikz():
    """The same plot for the paper, with lengths in centimeters."""
    width, height, tick = 13.4, 4.95, .1

    def x(secrets):
        return f'{width * secrets / SECRETS:.2f}'

    def y(chance):
        return f'{height * (chance - Y_LOW) / (Y_HIGH - Y_LOW):.2f}'

    lines = [r'\begin{tikzpicture}[font=\footnotesize,line join=round]']
    for name, color in ('red', RED), ('blue', BLUE), ('gray', GRAY):
        lines.append(rf'\definecolor{{coin{name}}}{{HTML}}{{{color[1:].upper()}}}')
    lines.append(rf'\draw[coingray,line width=.5pt,dashed] (0,{y(1 / 2)}) -- ({width},{y(1 / 2)});')
    for chances in walks():
        color = 'coinblue' if settles_on_one(chances) else 'coinred'
        points = ' -- '.join(f'({x(i)},{y(chance)})' for i, chance in enumerate(chances))
        lines.append(rf'\draw[{color},line width=.9pt,opacity=.8] {points};')
    lines.append(rf'\draw[line width=.6pt] (0,{height}) -- (0,0) -- ({width},0);')
    for secrets in range(0, SECRETS + 1, 10):
        lines.append(rf'\draw[line width=.6pt] ({x(secrets)},0) -- ++(0,-{tick}) node[below,inner sep=2pt] {{${secrets}$}};')
    for chance, label in Y_TICKS.items():
        lines.append(rf'\draw[line width=.6pt] (0,{y(chance)}) -- ++(-{tick},0) node[left,inner sep=2pt] {{${label}$}};')
    lines.append(rf'\node[below] at ({width / 2:.2f},-.55) {{{X_LABEL}}};')
    lines.append(rf'\node[rotate=90,above] at (-.8,{height / 2:.2f}) {{{Y_LABEL}}};')
    lines.append(r'\end{tikzpicture}')
    return '\n'.join(lines) + '\n'


# The table that follows one coin, in the note's README.
assert [round(100 * (1 - one)) for one in walk([1, 0, 1, 0, 1])] == [50, 25, 38, 19, 28, 14]

plt.rcParams.update({'font.family': 'sans-serif', 'font.sans-serif': ['Inter', 'DejaVu Sans'],
                     'svg.hashsalt': 'coins'})
coins_figure().savefig(NOTE / 'figures' / 'coins.svg', metadata={'Date': None})
(NOTE / 'tex' / 'fig-coins.tex').write_text(coins_tikz())
