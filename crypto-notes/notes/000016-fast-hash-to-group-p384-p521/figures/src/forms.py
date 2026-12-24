"""The data flow of each method, with every step as long as it takes."""
import re
from draw import *
from table import BACKENDS, CYCLES, NAME

core, backend, curve = "icx", "adx", "384"
cycles = lambda item, form="step": CYCLES[core, backend, curve, item, form] / 1000

# The C is straight-line code, so the order of the steps can be read off its calls.
source = "".join((NOTE / "code/c" / f).read_text() for f in ("curve.h", "derive.c", "fourth_root.c", "rfc9380.c"))
bodies = dict(re.findall(r"^(?:static|STEP) \w+ (\w+)\([^{]*\{\n(.*?)^}", source, re.M | re.S))
# function: its kind and the item that times it
heavy = {f"pow{two}_{e}": ("power", f"pow{two}_{e}") for two in ("", "2") for e in ("p1d4", "m3d4", "m7d8")}
heavy.update(fe_is_square=("symbol", "symbol"), fe_is_square2=("symbol", "symbol2"),
             fe_inv_is_square=("gcd", "inverse_symbol"), point_add=("addition", "point_add"))


per_lane = ("is_root", "root_and_inverse", "sswu_point")      # after a pair of steps, run once for each


def calls(name, lane=False):
    for f in re.findall(r"(\w+)\(", bodies[name]):
        yield from calls(f, lane or f in per_lane) if f in bodies and f not in heavy else [(f, lane)]


def steps(name, form, *expected):
    """The measured time and the steps: heavy ones with their own times, and the rest shared out by the number of products."""
    chain, rest, found = [["rest", 0]], cycles(name, form), []
    for f, lane in calls(name):
        assert f in heavy or not re.match("pow|fe_inv|fe_is_square", f)
        if f in heavy:
            kind, item = heavy[f]
            chain += [[kind, cycles(item)], ["lanes", 0], ["rest", 0]]
            rest -= cycles(item)
            found.append(f)
        chain[-2 if lane and re.match("pow2", item) else -1][1] += f in ("fe_mul", "fe_sqr")
    products = sum(n for kind, n in chain if kind in ("rest", "lanes"))
    assert tuple(found) == expected and 0.5 < rest / products / cycles("mul") < 2.5
    return cycles(name, form), [(k, t * rest / products if k in ("rest", "lanes") else t) for k, t in chain if t]


def pair(inputs, total, chain):
    lane = chain[:2] + [("rest", t) for kind, t in chain if kind == "lanes"]
    return total, [(v, lane) for v in inputs], [step for step in chain[2:] if step[0] != "lanes"]


test = lambda inputs, total, chain: (total, [(inputs, chain[:2]), ("t", [])], chain[2:])
alone = lambda inputs, total, chain: (total, [(inputs, chain[:-1])], chain[-1:])
# name, output, measured time, inputs with the steps that each starts (independent of one another), steps that follow
methods = (
    ("RFC 9380: two maps and an addition", "(X : Y : Z)",
     *pair(("u_0", "u_1"), *steps("sswu_hash", "projective", "pow2_m3d4", "point_add"))),
    ("A. Two roots", "(X : Y : Z)", *pair("st", *steps("derive_a", "projective", "pow2_p1d4"))),
    ("AC. Affine, two powers", "(x, y)", *pair("st", *steps("derive_ac", "affine", "pow2_m3d4"))),
    ("B. Symbol and root", "(X : Y : Z)", *test("s", *steps("derive_b", "projective", "fe_is_square", "pow_p1d4"))),
    ("C. Affine, no inversion", "(x, y)", *test("s", *steps("derive_c", "affine", "fe_is_square", "pow_m3d4"))),
    ("C′. Affine, one gcd", "(x, y)", *test("s, t", *steps("derive_c_gcd", "affine", "fe_inv_is_square", "pow_p1d4"))),
    ("D. $x$ only", "(X : Z)", *pair("st", *steps("derive_d", "x_only", "fe_is_square2"))),
    ("Fourth-root map", "(X : Y : Z)", *alone("u, v", *steps("fourth_root_shared", "projective", "pow_m7d8", "point_add"))),
)
colour = dict(power=P["g1"], symbol=P["purple"], gcd=P["purple"], rest=P["g4"], addition=P["green"])
s = SVG(540, 0, f"The steps of each method drawn to scale, for P-{curve} on {NAME[core]} with {BACKENDS[backend]}: a power takes "
        f"{cycles('pow_p1d4'):.0f} thousand cycles, two side by side {cycles('pow2_p1d4'):.0f}, a symbol {cycles('symbol'):.0f} and an addition {cycles('point_add'):.1f}. "
        "RFC 9380 and forms A and AC take two independent powers; forms B, C and C prime take a symbol or gcd and then one power; "
        "form D takes two independent symbols; the fourth-root map takes one power and an addition. Whole calls, in thousands of "
        "cycles: " + ", ".join(f"{name.split()[0].strip('.')} {total:.1f}" for name, _, total, *_ in methods) + ".")
y = s.title("The steps of each method, to scale",
            f"P-{curve} on {NAME[core]}, {BACKENDS[backend]}; whole calls in thousands of cycles.\n"
            "Independent steps are stacked, as long as the two take together.")
x0, h = 62, 21
k = 336 / max(max(sum(t for _, t in chain) for _, chain in lanes) + sum(t for _, t in rest) for *_, lanes, rest in methods)


def bar(x, y, chain):
    for kind, t in chain:
        s.rect(x, y, max(t * k - .6, 1), h, fill=colour[kind])
        if kind in ("power", "gcd"):
            s.text(x + t * k / 2, y + 15, kind, size=13.5, color="white" if kind == "power" else INK, anchor="middle")
        x += t * k
    return x


def choice(x, y):
    s.poly([(x - 6, y), (x, y - 6), (x + 6, y), (x, y + 6)], color=INK, w=1.4, fill="white", closed=True)


y += 16
for name, out, total, lanes, rest in methods:
    s.rule(y)
    s.rich(24, y + 23, name, size=16, bold=True)
    s.text(516, y + 23, f"{total:.1f}", size=16, bold=True, anchor="end")
    y += 32
    ends = []
    for i, (inputs, chain) in enumerate(lanes):
        s.math(x0 - 8, y + 16 + (h + 4) * i, inputs, size=16, color=SUB, anchor="end")
        ends.append(bar(x0, y + (h + 4) * i, chain))
    centre, x = y + (h + 4) * (len(lanes) - 1) / 2, max(ends)
    if len(lanes) == 2:                                                # the two lanes meet: a choice, or the addition
        c = centre + h / 2
        for i, end in enumerate(ends):
            lane = y + (h + 4) * i + h / 2
            s.path(f"M{end + 1:.2f},{lane} H{x + 3:.2f} Q{x + 12:.2f},{lane} {x + 12:.2f},{c}", color=SUB, w=1.4)
        s.line(x + 12, c, x + 24, c, color=SUB, w=1.4)
        if rest[0][0] != "addition":
            choice(x + 12, c)
    else:
        s.line(x + 1, centre + h / 2, x + 24, centre + h / 2, color=SUB, w=1.4)
    x += 24
    x = bar(x, centre, rest)
    arrow(s, (x + 4, centre + h / 2), (x + 20, centre + h / 2), SUB, w=1.4, head=6)
    s.math(x + 25, centre + 16, out, size=15.5, color=SUB)
    y += (h + 4) * len(lanes) + 6
s.rule(y)
for x, kind, text in ((24, "rest", "the rest"), (106, "symbol", "symbol"), (186, "addition", "addition")):
    s.rect(x, y + 14, 14, 14, fill=colour[kind])
    s.text(x + 20, y + 26, text, size=14.5, color=SUB)
choice(277, y + 21)
s.text(289, y + 26, "select", size=14.5, color=SUB)
s.bracket(516 - 10 * k, 516, y + 23, up=True)
s.text(516 - 10 * k - 8, y + 26, "10,000 cycles", size=14.5, color=SUB, anchor="end")
s.text(24, y + 50, "The rest of a call's time is shared out by products. Wires take no time.", size=14.5, color=SUB)
s.h = int(y + 70)
save(s, "forms")
