"""Prints the curve of the size in tex/count.tex and writes figures/count.svg."""
import random
from pathlib import Path

from count import best_overlap, flip, size

THETAS = (0.085, 0.10, 0.12, 0.14, 0.17, 0.20, 0.25, 0.30, 0.35, 0.40, 0.45, 0.50,
          0.55, 0.60, 0.70, 0.80, 0.90, 1.00, 1.10, 1.20, 1.30, 1.40, 1.45)
ERRORS, LENGTH, SECRETS = 128, 33600, 35
RED = "#c8452f"


def wrong_bits():
    """Draws the secrets of both parties and lists the pairs that meet in an odd number of positions."""
    rng = random.Random(3)
    alice, bob = ([set(rng.sample(range(LENGTH), ERRORS)) for _ in range(SECRETS)] for _ in range(2))
    return [(i, j) for i, a in enumerate(alice) for j, b in enumerate(bob) if len(a & b) % 2]


def text(x, y, words, anchor="middle", extra=""):
    return f'<text x="{x}" y="{y}" text-anchor="{anchor}" {extra}>{words}</text>'


def vector(name, y, marks):
    """A drawing of one error vector; the mark at 265 is the collision."""
    yield f'<rect x="70" y="{y}" width="340" height="24" fill="#f2f2f2" stroke="#666"/>'
    yield text(60, y + 17, name, "end")
    for x in marks:
        yield f'<rect x="{x}" y="{y}" width="4" height="24" fill="{RED if x == 265 else "#222"}"/>'


def svg(wrong):
    cells = "".join(f"M{510 + 6 * j} {32 + 6 * i}h6v6h-6z" for i, j in wrong)
    syndrome = LENGTH / 16000
    return "\n".join([
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 760 300" width="760" height="300"'
        ' font-family="Helvetica, Arial, sans-serif" font-size="14" fill="#222">',
        '<rect width="760" height="300" fill="#fff"/>',
        text(240.0, 62, f"{ERRORS} errors in {LENGTH:,} positions"),
        '<path d="M70 82v-8h340v8" fill="none" stroke="#666"/>',
        *vector("Alice", 98, (90, 139, 207, 265, 318, 386)),
        *vector("Bob", 138, (112, 164, 186, 265, 347, 369)),
        f'<rect x="258" y="91" width="18" height="78" rx="5" fill="none" stroke="{RED}" stroke-width="1.5"/>',
        text(267, 190, "a collision flips the shared bit", extra=f'fill="{RED}"'),
        '<rect x="510" y="32" width="210" height="210" fill="#f2f2f2"/>',
        f'<path fill="{RED}" d="{cells}"/>',
        '<rect x="510" y="32" width="210" height="210" fill="none" stroke="#666"/>',
        text(615.0, 22, f"Bob's {SECRETS} secrets"),
        text(500, 137.0, f"Alice's {SECRETS} secrets", extra='transform="rotate(-90 500 137.0)"'),
        text(240.0, 268, "One pair of secrets gives one shared bit."),
        text(240.0, 287, f"Each syndrome takes {syndrome:.1f} kB."),
        text(615.0, 268, f"{flip(ERRORS ** 2 / LENGTH):.0%} of the shared bits are wrong."),
        text(615.0, 287, f"{2 * SECRETS} syndromes take about {round(2 * SECRETS * syndrome, -1):.0f} kB."),
        "</svg>\n"])


if __name__ == "__main__":
    print("curve:", " ".join(f"({theta:.3g},{size(theta):.2f})" for theta in THETAS))
    theta = best_overlap()
    print(f"minimum: ({theta:.3f},{size(theta):.3f})")
    wrong = wrong_bits()
    print(f"table: {len(wrong)} of {SECRETS ** 2} shared bits wrong in this sample")
    (Path(__file__).parent.parent / "figures" / "count.svg").write_text(svg(wrong))
