"""Write the picture of three tables: figures/tables.svg and tex/fig-tables.tex.

The N = 144 entries of a table are laid out as a 12 x 12 grid. Each of N/T runs
seeks a random entry that is still unread and that no earlier run sought. The
seeds are chosen so that the last run seeks the same entry in all three tables.
"""
import random
from pathlib import Path

T = 12
N = T * T
NOTE = Path(__file__).resolve().parent.parent


def row(x):
    return range(x - x % T, x - x % T + T)


def scattered(rng, x):
    return {x, *rng.sample([z for z in range(N) if z != x], T - 1)}


def clustered(rng, x):
    return set(row(x))


def stopped(rng, x):
    return set(rng.sample([z for z in row(x) if z != x], 3))


def simulate(run, seed):
    """Return the entries read only by earlier runs, the last run, and its preimage."""
    rng = random.Random(seed)
    read, sought = set(), set()
    for _ in range(N // T):
        x = rng.choice([z for z in range(N) if z not in read | sought])
        last = run(rng, x)
        read |= last
        sought.add(x)
    return read - last, last, x


TABLES = [
    ("Scattered runs", "a third is unread", simulate(scattered, 46)),
    ("Clustered runs", "nothing is unread", simulate(clustered, 86)),
    ("Clustered, stopped early", "most is unread", simulate(stopped, 210)),
]


def svg():
    light, dark, dot = "#bcd0ea", "#1f4e8c", "#f08a00"

    def square(x, y, side, fill):
        return (f'<rect x="{x}" y="{y}" width="{side}" height="{side}" fill="{fill}"'
                ' stroke="#8a94a0" stroke-width="0.6"/>')

    def circle(x, y):
        return f'<circle cx="{x}" cy="{y}" r="4.5" fill="{dot}"/>'

    def legend(x, words):
        return f'<text x="{x}" y="268" font-size="13">{words}</text>'

    lines = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 680 282" width="680" height="282"'
             ' font-family="Helvetica,Arial,sans-serif" font-size="14" fill="#222">',
             '<rect width="680" height="282" fill="white"/>']
    for i, (title, caption, (earlier, last, x)) in enumerate(TABLES):
        left, top, side = 25 + 225 * i, 36, 15
        lines.append(f'<text x="{left + 90}" y="24" text-anchor="middle" font-weight="bold">{title}</text>'
                     f'<text x="{left + 90}" y="236" text-anchor="middle">{caption}</text>')
        for z in range(N):
            fill = dark if z in last else light if z in earlier else "white"
            lines.append(square(left + side * (z % T), top + side * (z // T), side, fill))
        lines.append(circle(left + side * (x % T + 0.5), top + side * (x // T + 0.5)))
    lines += [square(95, 257, 13, light) + legend(114, "read by earlier runs"),
              square(262, 257, 13, dark) + legend(281, "read by the last run"),
              circle(435, 263.5) + legend(446, "the preimage it seeks") + "</svg>"]
    return "\n".join(lines) + "\n"


def tex():
    def fill(entries, colour):
        cells = ",".join(f"{z % T}/{z // T}" for z in sorted(entries))
        return rf"\foreach \a/\b in {{{cells}}} \fill[{colour}] (\a,\b) rectangle ++(1,1);"

    lines = [r"\begin{tikzpicture}[x=3.3mm,y=-3.3mm,font=\small]"]
    for i, (title, caption, (earlier, last, x)) in enumerate(TABLES):
        lines += [rf"\begin{{scope}}[shift={{({15 * i},0)}}]",
                  fill(earlier, "blue!18"),
                  fill(last, "blue!55!black"),
                  r"\foreach \a in {0,...,12} \draw[gray,very thin] (\a,0)--(\a,12) (0,\a)--(12,\a);",
                  rf"\fill[orange] ({x % T + 0.5},{x // T + 0.5}) circle[radius=1mm];",
                  rf"\node[anchor=base] at (6,-.8) {{{title}}};"
                  rf"\node[anchor=base] at (6,13.5) {{{caption}}};",
                  r"\end{scope}"]
    return "\n".join(lines + [r"\end{tikzpicture}"]) + "\n"


if __name__ == "__main__":
    (NOTE / "figures" / "tables.svg").write_text(svg())
    (NOTE / "tex" / "fig-tables.tex").write_text(tex())
    for title, _, (earlier, last, _) in TABLES:
        print(f"{title}: {N - len(earlier) - len(last)} of {N} entries unread")
