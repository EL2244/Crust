"""Draws the figure of Section 6 from the first table of attack/estimates.out.

    python3 figures.py

Writes ../figures/attacks.svg and ../tex/fig-attacks.tex.
"""
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
LONG = 5190   # codes longer than this belong to the first half of a run; the others are duals, from the second
MARGIN = 25   # the algebraic estimates are drawn until they pass the low-weight attack by this many bits
XLIM, YLIM = (.19, .755), (0, 1250)
XLABEL = 'Rate of the code, from the first message to the last'
YLABEL = 'Cost for a quantum attacker (bits)'
LEVEL = 128
# Column of triples(), label, colour, marker, marker area, filled.
SERIES = [(2, 'Low-weight attack', '777777', 's', 9, True),
          (4, 'Our algebraic attack', 'D55E00', '^', 14, True),
          (3, 'The same, discounted', 'E69F00', '^', 14, False),
          (1, 'What the proof assumes', '0072B2', 'o', 9, True)]


def triples():
    """Rate along the run, assumed cost, codewords, discounted and algebraic cost of each triple."""
    table = (HERE / 'attack' / 'estimates.out').read_text().split('\n\n')[0].splitlines()[1:]
    rows = []
    for line in table:
        size, codewords, discounted, _, _, algebraic = (column.split() for column in line.split('|'))
        N, k, P = map(int, size)
        rows.append((k / N if N > LONG else 1 - k / N, P, float(codewords[0]), float(discounted[0]),
                     float(algebraic[0]) if algebraic else float('inf')))
    return sorted(rows)


def points(column):
    """The points (rate, cost) that are drawn for one column."""
    return [(r[0], r[column]) for r in triples() if r[column] < r[2] + MARGIN]


def svg():
    plt.rcParams.update({'font.family': ['Inter', 'DejaVu Sans'], 'svg.hashsalt': 'attacks'})
    fig, ax = plt.subplots(figsize=(7.4, 4.1))
    for column, label, colour, marker, area, filled in SERIES:
        style = {'color': '#' + colour} if filled else {'facecolors': 'none', 'edgecolors': '#' + colour,
                                                        'linewidths': .8}
        ax.scatter(*zip(*points(column)), s=area, marker=marker, label=label, **style)
    ax.axhline(LEVEL, color='black', linestyle='--', linewidth=.8)
    ax.text(.745, 140, f'Security level, {LEVEL}', ha='right', va='bottom')
    ax.set(xlim=XLIM, ylim=YLIM, xlabel=XLABEL, ylabel=YLABEL)
    ax.spines[['top', 'right']].set_visible(False)
    ax.legend(loc='lower center', bbox_to_anchor=(.5, 1), ncol=2, frameon=False, markerscale=1.6)
    fig.tight_layout()
    fig.savefig(HERE.parent / 'figures' / 'attacks.svg', metadata={'Date': None})


def tikz():
    width, height = 131, 58   # of the axes, in millimetres
    x = lambda rate: width * (rate - XLIM[0]) / (XLIM[1] - XLIM[0])
    y = lambda bits: height * (bits - YLIM[0]) / (YLIM[1] - YLIM[0])

    def mark(marker, area, scale):
        """The path of a marker around the current point."""
        r = f'{scale * area ** .5 / 2:.2f}pt'
        return {'s': f'+(-{r},-{r}) rectangle +({r},{r})', 'o': f'circle[radius={r}]',
                '^': f'+(-{r},-{r}) -- +({r},-{r}) -- +(0,{r}) -- cycle'}[marker]

    lines = [r'\begin{tikzpicture}[x=1mm,y=1mm,font=\footnotesize,line join=round]']
    for i, (column, label, colour, marker, area, filled) in enumerate(SERIES):
        draw = rf'\{"filldraw" if filled else "draw"}[series{i},line width={.8 if filled else .64}pt]'
        drawn = ','.join(f'({x(rate):.2f},{y(bits):.2f})' for rate, bits in points(column))
        key = (width / 2 - 40 + 45 * (i // 2), height + 9.5 - 4.8 * (i % 2))
        lines += [rf'\definecolor{{series{i}}}{{HTML}}{{{colour}}}',
                  rf'\foreach \p in {{{drawn}}}',
                  rf'  {draw} \p {mark(marker, area, .8)};',
                  rf'{draw} ({key[0]:.2f},{key[1]:.2f}) {mark(marker, area, 1.28)};',
                  rf'\node[right] at ({key[0] + 2:.2f},{key[1]:.2f}) {{\strut {label}}};']
    lines += [rf'\draw[densely dashed,line width=.64pt] (0,{y(LEVEL):.2f}) -- ({width},{y(LEVEL):.2f});',
              rf'\node[above left,inner sep=0pt] at ({x(.745):.2f},{y(140):.2f}) {{Security level, ${LEVEL}$}};',
              rf'\draw[line width=.64pt,line join=miter] (0,{height}) -- (0,0) -- ({width},0);']
    lines += [rf'\draw[line width=.64pt] ({x(t / 10):.2f},0) -- +(0,-1) node[below] {{${t / 10}$}};'
              for t in range(2, 8)]
    lines += [rf'\draw[line width=.64pt] (0,{y(t):.2f}) -- +(-1,0) node[left] {{${t}$}};'
              for t in range(0, YLIM[1], 200)]
    lines += [rf'\node[below] at ({width / 2},-6) {{{XLABEL}}};',
              rf'\node[above,rotate=90] at (-10.5,{height / 2}) {{{YLABEL}}};',
              r'\end{tikzpicture}']
    (HERE.parent / 'tex' / 'fig-attacks.tex').write_text('\n'.join(lines) + '\n')


if __name__ == '__main__':
    svg()
    tikz()
