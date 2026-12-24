#!/usr/bin/env python3
"""Draw lattice.svg from the parameters and computed sizes of designs/d-lattice.

Everything is laid out in points on a sheet 17 cm wide, with y running down. The script exits with
status 1 if any text overlaps other text or a line, or leaves its cell or the sheet.
"""
import itertools, json, math, re, sys
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import font_manager
from matplotlib.patches import FancyBboxPatch, Rectangle

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "designs").is_dir())

W, DPI, SMALLEST = 17 / 2.54 * 72, 360, 6.4
# The hues are Okabe and Ito's.
INK, SOFT, GREY, RULE = "#1a1a1a", "#555555", "#808080", "#e4e4e4"
BLUE, RED = "#0067a5", "#c85500"
SAND, SKY, PALE = "#fbd596", "#e3f0f9", "#fef4df"
plt.rcParams.update({"svg.fonttype": "path", "svg.hashsalt": "vrf", "text.hinting": "none"})
FONTS = {Path(f).stem: f for f in sorted(font_manager.findSystemFonts(), key=lambda f: Path(f).suffix)
         if Path(f).name.startswith("Inter-")}


def font(size, weight, italic):
    name = "Inter-" + ((weight + "Italic").replace("Regular", "") if italic else weight)
    if name in FONTS:
        return font_manager.FontProperties(fname=FONTS[name], size=size)
    return font_manager.FontProperties(family=["Inter", "sans-serif"], size=size, weight=weight.lower(),
                                       style="italic" if italic else "normal")


def exact(n):
    return f"{round(n):,} B"


def rounded(n):
    for unit, scale in (("MB", 1e6), ("kB", 1e3)):
        if n >= scale:
            v = n / scale
            return (f"{v:.1f}".removesuffix(".0") if v < 10 else f"{v:.0f}") + " " + unit
    return exact(n)


def meet(a, b):
    return a[0] < b[2] and b[0] < a[2] and a[1] < b[3] and b[1] < a[3]


class Sheet:
    """A figure that remembers where its text and lines are."""

    def __init__(self, name, height):
        self.name, self.h, self.texts, self.solids = name, height, [], []
        self.fig = plt.figure(figsize=(W / 72, height / 72), dpi=DPI, facecolor="white")
        self.ax = self.fig.add_axes((0, 0, 1, 1), xlim=(0, W), ylim=(height, 0))
        self.ax.axis("off")
        self.renderer = self.fig.canvas.get_renderer()

    def width(self, s, size, weight="Regular", italic=False):
        return self.renderer.get_text_width_height_descent(s, font(size, weight, italic), False)[0] * 72 / DPI

    def text(self, x, y, s, size=7, weight="Regular", italic=False, colour=INK, ha="left", within=None, turn=0):
        assert size >= SMALLEST
        t = self.ax.text(x, y, s, fontproperties=font(size, weight, italic), color=colour, ha=ha,
                         va="baseline", rotation=turn, rotation_mode="anchor", zorder=9)
        (x0, y1), (x1, y0) = self.ax.transData.inverted().transform(t.get_window_extent(self.renderer))
        self.texts.append(((x0, y0, x1, y1), s, within))
        return x0, y0, x1, y1

    def paragraph(self, x, y, s, room, size=7, pitch=None, **kw):
        lines = [""]
        for word in s.split(" "):
            if lines[-1] and self.width(lines[-1] + " " + word, size, kw.get("weight", "Regular")) > room:
                lines.append(word)
            else:
                lines[-1] = (lines[-1] + " " + word).strip()
        for line in lines:
            self.text(x, y, line, size, **kw)
            y += pitch or size * 1.3
        return y

    def box(self, x0, y0, x1, y1, fill="none", edge="none", lw=0.6, r=0, z=1):
        kw = dict(facecolor=fill, edgecolor=edge, linewidth=lw, zorder=z)
        self.ax.add_patch(FancyBboxPatch((x0, y0), x1 - x0, y1 - y0, f"round,pad=0,rounding_size={r}", **kw)
                          if r else Rectangle((x0, y0), x1 - x0, y1 - y0, **kw))

    def line(self, points, colour=RULE, lw=0.5, z=2, solid=None):
        self.ax.plot(*zip(*points), color=colour, lw=lw, zorder=z, solid_capstyle="butt")
        for (xa, ya), (xb, yb) in zip(points, points[1:]) if solid else ():
            n = int(math.hypot(xb - xa, yb - ya)) + 1
            for i in range(n + 1):
                x, y = xa + (xb - xa) * i / n, ya + (yb - ya) * i / n
                self.solids.append(((x - lw / 2, y - lw / 2, x + lw / 2, y + lw / 2), solid))

    def heading(self, title, subtitle):
        self.text(6, 17, title, 12, "SemiBold")
        return self.paragraph(6, 30, subtitle, W - 12, 7.5, colour=SOFT)

    def finish(self):
        faults = [f"{s!r} overlaps {t!r}" for (a, s, _), (b, t, _) in itertools.combinations(self.texts, 2) if meet(a, b)]
        for a, s, within in self.texts:
            faults += sorted({f"{s!r} overlaps {what}" for b, what in self.solids if meet(a, b)})
            for b, what in ((within, "its cell"), ((2, 2, W - 2, self.h - 2), "the sheet")):
                if b and not (b[0] + 1 <= a[0] and b[1] + 1 <= a[1] and a[2] <= b[2] - 1 and a[3] <= b[3] - 1):
                    faults.append(f"{s!r} leaves {what}")
        self.fig.savefig(HERE / f"{self.name}.svg", metadata={"Date": None})
        print(f"{self.name}: {len(self.texts)} texts, {len(faults)} faults", *faults, sep="\n  ")
        return faults


LATTICE = ROOT / "designs" / "d-lattice"
DEGREE, BOUND = 256, 8  # SPEC.md, sections 1 and 6.


def lattice_numbers():
    """Return the parameters, the mean bytes of each part of a proof, for each layer its rank, split and bytes, and the totals."""
    p = json.loads((LATTICE / "params.json").read_text())["1"]
    out = (LATTICE / "calc.out").read_text()
    proof, key = (round(float(v)) for v in re.search(r"Category 1: proof ([\d.]+) B.*?; key (\d+) B", out).groups())
    line = next(l for l in out.splitlines() if "padding" in l)
    mean = {k: float(v) for k, v in re.findall(r"'?(\w+)'?:? ([\d.]+)", line)}
    parts = {"z": mean["z"], "c": mean["c"], "hints": mean["hints1"] + mean["hints2"], "padding": mean["padding"], "w": mean["claim"]}
    n, bits = p["ranks"], (p["q"] - 1).bit_length()
    layers = [(n[i + 1], 1, digits * n[i + 1] * DEGREE * logq // 8) for i, (logq, _, digits, *_) in enumerate(p["layers"])]
    layers += [(rank, r, r * rank * DEGREE * bits // 8) for rank, r in zip([n[2]] * 3 + [n[3]], p["radices"])]
    binding = p["bind"] * DEGREE * bits // 8
    assert sum(l[2] for l in layers) + binding == key and math.prod(p["radices"]) == p["T"]
    assert sum(map(round, parts.values())) == proof == p["body"] + round(parts["w"])
    return p, parts, layers, binding, proof, key


def draw_lattice():
    p, parts, layers, binding, proof, key = lattice_numbers()
    T, sub = p["T"], lambda i: "₀₁₂₃₄₅₆₇₈₉"[i]
    s = Sheet("lattice", 561)

    def formula(x, y, words, size=7.5, weight="Medium", colour=INK, **kw):
        """Set a line of text, and draw the angle brackets that the font lacks."""
        for piece in re.split("([⟨⟩])", words):
            if piece in ("⟨", "⟩"):
                a, b = (0.36 * size, 0.1 * size)[::1 if piece == "⟨" else -1]
                s.ax.plot([x + a, x + b, x + a], [y - 0.78 * size, y - 0.3 * size, y + 0.18 * size], color=colour, lw=0.085 * size, zorder=9)
                x += 0.46 * size
            elif piece:
                lead = s.width("x" + piece, size, weight) - s.width("x" + piece.lstrip(), size, weight)
                s.text(x + lead, y, piece.strip(), size, weight, colour=colour, **kw)
                x += s.width(piece + "x", size, weight) - s.width("x", size, weight)

    def arrow(points, colour=SOFT, lw=0.6):
        (xa, ya), (xb, yb) = points[-2:]
        d = math.hypot(xb - xa, yb - ya)
        ux, uy = (xb - xa) / d, (yb - ya) / d
        s.line(points[:-1] + [(xb - 3 * ux, yb - 3 * uy)], colour, lw, z=4, solid="an arrow")
        s.ax.fill([xb, xb - 3.6 * ux - 1.6 * uy, xb - 3.6 * ux + 1.6 * uy], [yb, yb - 3.6 * uy + 1.6 * ux, yb - 3.6 * uy - 1.6 * ux],
                  color=colour, lw=0, zorder=4)

    s.heading(f"How the lattice VRF verifies: one response becomes {T}",
              "Sizes are for NIST category 1. Each bar is a response, and its height shows how many coefficients it has.")
    for x, fill, edge, words in ((6, PALE, SAND, "Needs no soundness: only decompression, so a dishonest key gains nothing"),
                                 (290, SKY, BLUE, "Gives soundness, for any string offered as a key")):
        s.box(x, 39.3, x + 14, 47.5, fill, edge, 0.7, r=1.5)
        s.text(x + 18, 46, words)
    k0, k1, x0, x1, xc, xw = 13, 128, 138, 449, 460, 472  # Key cells, the verifier's steps, and the lines that carry c and v.
    f0, f1, xl = 146.4, 325.6, 332  # The fan and its labels.
    mid = (f0 + f1) / 2

    s.text(6, 67, f"Public key: {rounded(key)}", 8.5, "SemiBold")
    s.paragraph(6, 78, f"A chain of encryptions leads from a secret s of {p['ranks'][0] * DEGREE} coefficients to the VRF’s key k, of "
                f"{p['ranks'][-1] * DEGREE:,}. Layer i is tᵢ.", k1 - 8, 6.8, 8.4, colour=SOFT)
    s.text(x0, 67, f"Proof: {exact(proof)}", 8.5, "SemiBold")
    cells = [(x0, 186, "hints", "for roundings", "hints"), (190, 282, "response z = y + c·s", f"{p['ranks'][0] * DEGREE} coefficients", "z"),
             (286, 386, "challenge c", f"{T} small integers", "c"), (390, 476, "claim v ≈ ⟨b, k⟩", f"{p['m']} numbers", "w")]
    s.text((x0 + 386) / 2, 78.5, f"fixed at {exact(p['body'])}: so short that no two proofs pass with different k", 6.8, "Medium", colour=BLUE, ha="center")
    s.line([(x0, 85), (x0, 82.5), (386, 82.5), (386, 85)], BLUE, 0.8, solid="a bracket")
    for a, b, name, gloss, part in cells:
        cell = (a, 87, b, 111)
        s.box(*cell, "white", GREY, 0.6, r=2.5)
        formula(a + 4, 97, name, 7.5, "SemiBold", within=cell)
        s.text(a + 4, 106.5, gloss, 6.5, colour=SOFT, within=cell)
        s.text(b - 4, 97 if part == "hints" else 106.5, exact(parts[part]), 7, "Medium", ha="right", within=cell)

    top, y, scale = 123, 172, 40 / (p["ranks"][-1] * DEGREE)
    heights = [26] * 5 + [58]
    bottom = y + sum(heights) + 4
    s.box(x0, top, x1, bottom, PALE, SAND, 0.7, r=3)
    s.text(x0 + 6, top + 12, "Expand", 8.5, "SemiBold")
    s.paragraph(x0 + 6, top + 22, "Each layer turns a response for s into ones for the next, s′.", 88, 6.8, 8.4, colour=SOFT)
    for i, (word, line) in enumerate((("Encrypt", "t + a·s ≈ Δ·s′"), ("Decrypt", "c·t + a·z ≈ Δ·c·s′ + a·y"),
                                      ("Round", "y′ + c·s′ is left, where y′ is the leading digits of a·y"),
                                      ("Split", "zeros in s′ give each branch its own share of c"))):
        s.text(mid + 12, top + 11.5 + 10 * i, word, 6.8, colour=SOFT)
        s.text(mid + 43, top + 11.5 + 10 * i, line, 7, "Medium", within=(mid, top, x1, y))
    arrow([(162, 111), (162, top)])
    arrow([(340, 111), (340, top)])

    def bars(count, length, foot):
        pitch = (f1 - f0) / count
        xs, w = [f0 + pitch * (i + 0.5) for i in range(count)], min(4, 0.6 * pitch)
        for x in xs:
            s.box(x - w / 2, foot - length * scale, x + w / 2, foot, RED, z=5)
        return xs

    foot = y - 3
    xs = bars(1, p["ranks"][0] * DEGREE, foot)
    arrow([(mid, 111), (mid, foot - p["ranks"][0] * DEGREE * scale - 0.5)])
    names, count = ["s"] + [f"s{sub(i)}" for i in range(1, 6)] + ["k"], 1
    for i, ((rank, r, size), h) in enumerate(zip(layers, heights), 1):
        cell = (k0, y, k1, y + 23)
        s.box(*cell, PALE, SAND, 0.7, r=2.5)
        s.text(k0 + 4, y + 9.5, f"t{sub(i)}", 7.5, "SemiBold", within=cell)
        s.text(k0 + 15, y + 9.5, f"{names[i]} under {names[i - 1]}", 7.5, "Medium", within=cell)
        s.text(k1 - 4, y + 9.5, rounded(size), 7, colour=SOFT, ha="right", within=cell)
        if r == 1:
            s.text(k0 + 4, y + 18.6, f"at {p['layers'][i - 1][2]} scales Δ, with no zeros", 6.5, colour=SOFT, within=cell)
        else:  # Part 0 of an element, at the stride that equals the number of responses so far (SPEC.md, section 3).
            u = (k1 - k0 - 8) / DEGREE
            s.box(k0 + 4, y + 13.5, k1 - 4, y + 19.5, "white", RED, 0.3, z=2)
            for n in range(0, DEGREE, count * r):
                s.box(k0 + 4 + n * u, y + 13.5, k0 + 4 + (n + count) * u, y + 19.5, RED, z=3)
        last, head = foot, y + h - 3 - rank * DEGREE * scale
        foot, count, parents = y + h - 3, count * r, xs
        xs = bars(count, rank * DEGREE, foot)
        for j, x in enumerate(xs):
            s.line([(parents[j // r], last), (x, head)], "#d9ae66", 0.5 if count <= 16 else 0.3, z=3)
        ya = y + 5
        s.box(x0 + 4, ya - 5.5, x1 - 4, ya + 5.5, "white", r=2, z=2)
        arrow([(k1, ya), (x0 + 4, ya)])
        s.text(xl, ya + 2.4, "decrypt, round" + (f", split by {r}" if r > 1 else " with hints"), 6.8, colour=SOFT)
        edge = s.text(xl, y + 21, f"{count} response{'s' * (count > 1)} of {rank * DEGREE:,}", 7.5, "SemiBold")[2]
        if i == 1:
            s.text(edge + 2, y + 21, "coefficients", 6.8, colour=SOFT, within=(xl, y, x1, y + h))
        y += h
    s.text(xl, y - h + 34, "zⱼ = yⱼ + cⱼ·k", 7.5, "Medium")
    s.paragraph(xl, y - h + 44, "one for each coefficient cⱼ of c", x1 - xl - 8, 6.8, 8.4, colour=SOFT)

    top = bottom + 7
    y, rows = top + 19, (34, 25, 25, 25)
    end = y + sum(rows) + 9 * 3 + 6
    s.box(x0, top, x1, end, SKY, BLUE, 0.7, r=3)
    s.text(x0 + 6, top + 12, f"Test all {T}", 8.5, "SemiBold")
    a, b, c, d = x0 + 6, 290, 298, x1 - 6
    for (xa, xb), head, line, gloss in (((a, b), "Binding test", "leading digits of cⱼ·t₇ + a₇·zⱼ", "It holds the owner to one k."),
                                        ((c, d), "Claim test", "leading digits of ⟨b, zⱼ⟩ − cⱼ·v", "b is hashed from the key and the input.")):
        cell = (xa, y, xb, y + rows[0])
        s.box(*cell, "white", BLUE, 0.6, r=2.5, z=2)
        s.text(xa + 5, y + 10, head, 7.5, "SemiBold", colour=BLUE, within=cell)
        formula(xa + 5, y + 20, line, 7.5, within=cell)
        s.text(xa + 5, y + 29, gloss, 6.8, colour=SOFT, within=cell)
        arrow([((xa + xb) / 2, y + rows[0]), ((xa + xb) / 2, y + rows[0] + 9)], BLUE)
    for x in (b - 12, c + 12):
        arrow([(x, foot + 3), (x, y)])
    s.line([(f0, foot + 1), (f0, foot + 3), (f1, foot + 3), (f1, foot + 1)], SOFT, 0.6, z=4)
    arrow([(xc, top + 9), (x1, top + 9)])
    cell = (6, y - 8, k1, y + 44)
    s.box(*cell, SKY, BLUE, 0.7, r=2.5)
    s.text(k0 + 4, y + 2, "t₇", 7.5, "SemiBold", within=cell)
    s.text(k0 + 15, y + 2, "LWE samples of k", 7.5, "Medium", within=cell)
    s.text(k1 - 4, y + 2, rounded(binding), 7, colour=SOFT, ha="right", within=cell)
    s.text(k0 + 4, y + 15, "t₇ + a₇·k ≈ 0", 7.5, "Medium", within=cell)
    s.text(k1 - 4, y + 15, f"{p['bind'] * DEGREE:,} samples", 6.5, colour=SOFT, ha="right", within=cell)
    s.paragraph(k0 + 4, y + 28, "The matrix a₇ is hashed from t₁ to t₆, so the owner cannot pick it.", k1 - k0 - 8, 6.8, 8.4, colour=SOFT, within=cell)
    ends = bottom - 4 - heights[-1] + 23
    s.line([(k0 - 2, 172), (8, 172), (8, ends), (k0 - 2, ends)], BLUE, 0.8, solid="a bracket")
    arrow([(8, ends), (8, y - 8)], BLUE, 0.8)
    s.paragraph(k0 + 4, ends + 10, "A strip is one encrypted polynomial, with its zeros in white. A quarter full splits by 4, and half full by 2.",
                k1 - k0 - 4, 6.5, 8, colour=SOFT)
    s.text(13, y - 12.5, "hash", 6.8, "Medium", colour=BLUE)
    arrow([(k1, y + 17), (a, y + 17)])
    hops = (y + 17, y + rows[0] + 9 + rows[1] / 2)
    y += rows[0] + 9
    steps = (("Hash", f"the key, the input, v and all these digits to {T} bits", "They must be the digits that the prover hashed before it knew c."),
             ("Accept", f"if bit j equals cⱼ modulo 2 and |cⱼ| ≤ {BOUND}, for every j", "With its digits fixed, a false output passes for at most one string of bits."),
             ("Output", "a hash of J·v, rounded; refuse if J·v is near a rounding boundary",
              f"J = lcm(1, 3, …, {2 * BOUND - 1}) clears the shifts, such as 1/3, that the tests miss."))
    for (head, line, gloss), h in zip(steps, rows[1:]):
        cell = (a, y, d, y + h)
        s.box(*cell, "white", BLUE, 0.6, r=2.5, z=2)
        s.text(a + 5, y + 10.3, head, 7.5, "SemiBold", colour=BLUE, within=cell)
        s.text(a + 38, y + 10.3, line, 7.5, "Medium", within=cell)
        s.text(a + 38, y + 19.8, gloss, 6.8, colour=SOFT, within=cell)
        if head != "Output":
            arrow([((a + d) / 2, y + h), ((a + d) / 2, y + h + 9)], BLUE)
        if head == "Accept":
            arrow([(340, 116), (xc, 116), (xc, y + h / 2), (d, y + h / 2)])
        if head == "Output":
            arrow([(xw, 111), (xw, y + h / 2), (d, y + h / 2)])
        y += h + 9
    for y in hops:  # The branches of v pass over the line for c.
        arrow([(xw, y), (d, y)])
        s.box(xc - 2, y - 2.5, xc + 2, y + 2.5, "white", z=4.5)
        s.line([(xc - 2.5, y), (xc + 2.5, y)], SOFT, 0.6, z=4.6)
    s.text(xc - 3, 250, "c", 7.5, "SemiBold", ha="right")
    s.text(xw - 3, 250, "v", 7.5, "SemiBold", ha="right")
    s.paragraph(6, end + 13, "Layers 1 and 2 have small moduli, so they encrypt at one scale for each digit of the next response, and hints correct their "
                f"roundings. The matrices a₁ to a₆ serve all keys. The parts of the proof have mean sizes, and {exact(parts['padding'])} of padding are not drawn.",
                W - 12, 6.6, colour=SOFT)
    return s.finish()


if __name__ == "__main__":
    sys.exit(1 if draw_lattice() else 0)
