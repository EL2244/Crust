"""Time as a share of RFC 9380's, on every core that was measured."""
import math

from draw import *
from table import BACKENDS, CYCLES, DERIVE, FOURTH, NAME, RFC, best

CURVES, FORMS = ("384", "521"), ("projective", "affine")
MAPS = (("DERIVE", DERIVE, P["blue"]), ("fourth-root map", FOURTH, P["vermil"]))
share = {(form, b, n, name): [best(c, b, n, items, form) / best(c, b, n, RFC, form)
                              for c in NAME if (c, b, n, "derive_a", form) in CYCLES]
         for form in FORMS for b in BACKENDS for n in CURVES for name, items, _ in MAPS}
least, most = (f(x for k, v in share.items() if k[3] == "DERIVE" for x in v) for f in (min, max))
WHERE = dict(portable="", adx="x86-64, ", ifma="x86-64, ", a64="Arm, ")
CAVEAT = ("For affine output, RFC 9380 and the fourth-root map may take the\n"
          "inversion inside the power, where they give the identity on rare inputs.")

s = SVG(540, 0, f"Time as a share of the time of RFC 9380 on {len(NAME)} cores, by backend, curve and form of the output. "
        + " ".join(f"{form.capitalize()}, {BACKENDS[b]}, P-{n}, {name}: {min(v):.2f} to {max(v):.2f}."
                   for (form, b, n, name), v in share.items()) + " " + CAVEAT.replace("\n", " "))
y = s.title(f"DERIVE takes {least:.0%} to {math.ceil(100 * most)}% of RFC 9380's time",
            "A dot for each core; fastest program of each map; no hashing.")
x = 24
for name, _, colour in MAPS:
    s.circle(x + 5, y + 25, 4.5, fill=colour)
    s.text(x + 16, y + 30, name, size=15, color=colour, bold=True)
    x += 96
y += 44

lo, hi, width, row = 0.42, 1.22, 186, 42
at = lambda n, v: (122, 330)[CURVES.index(n)] + width * (v - lo) / (hi - lo)
assert all(lo < x < hi for v in share.values() for x in v)
for form in FORMS:
    s.rule(y)
    s.text(24, y + 25, form.capitalize(), size=17, bold=True)
    top, bottom = y + 36, y + 36 + row * len(BACKENDS)
    for n in CURVES:
        s.text(at(n, .5), y + 25, f"P-{n}", size=15.5, bold=True)
        s.text(at(n, 1), y + 25, "RFC 9380", size=13.5, color=SUB, anchor="middle")
        for v in (0.5, 0.75, 1):
            s.line(at(n, v), top, at(n, v), bottom, color=INK if v == 1 else P["line"], w=1.4 if v == 1 else .8)
            s.text(at(n, v), bottom + 17, f"{v:.0%}", size=13.5, color=SUB, anchor="middle")
    for i, b in enumerate(BACKENDS):
        c = top + row * (i + .5)
        s.text(24, c - 2, BACKENDS[b], size=15.5)
        cores = len(share[form, b, "384", "DERIVE"])
        s.text(24, c + 14, f"{WHERE[b]}{cores} core{'s' * (cores > 1)}", size=13.5, color=SUB)
        for n in CURVES:
            for j, (name, _, colour) in enumerate(MAPS):
                v, line = share[form, b, n, name], c - 7 + 14 * j
                s.line(at(n, min(v)), line, at(n, max(v)), line, color=colour, w=1.2)
                for x in v:
                    s.rect(at(n, x) - 4, line - 4, 8, 8, fill=colour, r=4, opacity=.55)
    y = bottom + 32
s.h = int(s.text(24, y + 14, CAVEAT, size=14.5, color=SUB) + 22)
save(s, "cost")
