"""Writes ../figures/threshold.svg: the boundary sqrt(a) + sqrt(b) = sqrt(lambda) of Theorem 1.2, with lambda = n^2/(4M)."""
from pathlib import Path

LEFT, BOTTOM, UNIT = 90, 340, 300  # the origin, and the length of lambda, in pixels
STEPS = 60


def pixel(a, b):
    """The position of the bidegree (a lambda, b lambda)."""
    return LEFT + UNIT * a, BOTTOM - UNIT * b


def points(bidegrees):
    return " ".join("%.1f,%.1f" % pixel(a, b) for a, b in bidegrees)


curve = [(t * t, (1 - t) * (1 - t)) for t in (i / STEPS for i in range(STEPS + 1))]
# The line a + b = lambda/2 touches the curve at a = b = lambda/4.
line = "M%d %dL%d %d" % (pixel(0, 1 / 2) + pixel(1 / 2, 0))
touch = pixel(1 / 4, 1 / 4)

svg = f"""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 520 380" width="520" height="380" font-family="Helvetica, Arial, sans-serif" font-size="15">
<rect width="520" height="380" fill="white"/>
<polygon points="{points([(0, 0)] + curve)}" fill="#dbe6f7"/>
<polyline points="{points(curve)}" fill="none" stroke="#1f4690" stroke-width="2"/>
<path d="M90 26V340H420" fill="none" stroke="black"/>
<path d="{line}" stroke="black" stroke-dasharray="5 4"/>
<circle cx="{touch[0]:.0f}" cy="{touch[1]:.0f}" r="3.5"/>
<g text-anchor="middle"><text x="390" y="361">n²/(4M)</text><text x="90" y="18">degree in y</text><text x="138" y="310">almost all</text><text x="138" y="328">are regular</text><text x="310" y="150">no bilinear system is regular</text></g>
<text x="82" y="46" text-anchor="end">n²/(4M)</text>
<text x="427" y="345">degree in x</text>
<text x="176" y="258">total degree n²/(8M)</text>
</svg>
"""

(Path(__file__).resolve().parent.parent / "figures" / "threshold.svg").write_text(svg, encoding="utf-8")
