"""The coil of arrows for the whole cube and for majority.

The cube has binom(n, j) monomials of degree j, each an arrow of length 1 turned
by j*theta. Laid end to end in order of degree they pass through the points

    P_k = sum over j < k of binom(n, j) * exp(-i*j*theta).

The program writes figures/coil.svg, prints the coordinates of the same curve in
tex/fig-coil.tex, and checks that they are the ones in that file.
"""
import cmath
import math
import re
from pathlib import Path

NOTE = Path(__file__).resolve().parent.parent
N, THETA = 101, 0.5
HALF = (N + 1) // 2  # majority has the monomials of degree below n/2
SPAN = 24            # degrees drawn on each side; the others are too short to see
SCALE = 15           # centimetres for 2^n arrows


def partial_sums():
    """The points P_0, ..., P_{n+1}, in units of 2^n arrows."""
    points = [0j]
    for j in range(N + 1):
        points.append(points[-1] + math.comb(N, j) / 2**N * cmath.exp(-1j * j * THETA))
    return points


def curves():
    """The first half of the coil, the second half, and the end, in centimetres."""
    p = [SCALE * z for z in partial_sums()]
    return p[HALF - SPAN:HALF + 1], p[HALF:HALF + SPAN + 1], p[-1]


def svg():
    first, second, end = curves()

    def px(z):  # pixels, with the y axis pointing down
        return complex(197.8, 253.0) + 73.6 * z.conjugate()

    def points(zs):
        return " ".join(f"{z.real:.1f},{z.imag:.1f}" for z in zs)

    def line(zs, colour, width):
        return (f'<polyline points="{points(zs)}" fill="none" stroke="{colour}" '
                f'stroke-width="{width}" stroke-linejoin="round"/>')

    def text(z, colour, words):
        return f'<text x="{z.real:.1f}" y="{z.imag:.1f}" text-anchor="middle" fill="{colour}">{words}</text>'

    warm, grey, black = "#c2571a", "#999", "#222"
    start, stop, tip, middle = px(0j), px(first[-1]), px(end), px(end / 2)
    u = (tip - start) / abs(tip - start)
    head = [tip, tip - 9.2 * u + 3.45j * u, tip - 9.2 * u - 3.45j * u]
    return "\n".join([
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 460 377" width="460" '
        'font-family="Helvetica, Arial, sans-serif" font-size="14">',
        '<rect width="460" height="377" fill="white"/>',
        line(map(px, second), grey, 1.3),
        line(map(px, first), warm, 2),
        f'<circle cx="{stop.real:.1f}" cy="{stop.imag:.1f}" r="3.2" fill="{warm}"/>',
        f'<polygon points="{points(head)}" fill="{black}"/>',
        line([start, tip - 6.9 * u], black, 2.4),
        text(stop - 12.1j, warm, "majority stops here"),
        line([middle + 6.9j, middle + 89.7j], black, 0.6),
        text(middle + 105.2j, black, "the whole coil, from start to finish"),
        "</svg>\n",
    ])


def numbers(path):
    return [float(x) for x in re.findall(r"-?\d+\.\d+", path)]


def main():
    p = partial_sums()
    closed_form = math.cos(THETA / 2) ** N * cmath.exp(-0.5j * N * THETA)
    assert abs(p[-1] - closed_form) < 1e-12  # (1 + exp(-i*theta))^n / 2^n
    print(f"n = {N}, theta = {THETA}, distances in units of 2^n arrows")
    print(f"whole cube {abs(p[-1]):.4f}, majority {abs(p[HALF]):.4f}")

    first, second, end = curves()
    tex = (NOTE / "tex" / "fig-coil.tex").read_text()
    drawn = [numbers(m) for m in re.findall(r"\(-?\d.*\)", tex)]
    for name, zs in ("first half", first), ("second half", second), ("sum", [0j, end]):
        path = "--".join(f"({z.real:.3f},{z.imag:.3f})" for z in zs)
        assert numbers(path) in drawn, name
        print(f"{name}: {path}")

    (NOTE / "figures" / "coil.svg").write_text(svg())


if __name__ == "__main__":
    main()
