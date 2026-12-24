"""Chooses the plans of EkexMemory/Numbers/Ends.lean, in floating point. Lean checks them exactly."""
import re
from math import ceil, comb, floor, lgamma, log, log10, log2, sqrt
from pathlib import Path

TEXT = (Path(__file__).resolve().parent.parent / "EkexMemory/Definitions/Parameters.lean").read_text()
ROUNDS = [tuple(map(int, x)) for x in re.findall(r"\((\d+), (-?\d+)\)", TEXT.split("def eKEX402")[0])]
TRIPLES = [tuple(map(int, x)) for x in re.findall(r"\((\d+), (\d+), (\d+)\)", TEXT)]
p = 53


def lg_factorial(n): return lgamma(n + 1) / log(2)
def up(x, digits=4): return float(f"{ceil(x / 10 ** (e := floor(log10(x)) - digits + 1))}e{e}")


def plans(N, h, P, sizes, inner, outer, marked, d, t, usual, hint):
    def ways(c): return lg_factorial(sum(c)) + sum(x * log2(s) - lg_factorial(x) for x, s in zip(c, sizes) if x)
    shape = [sum(x) for x in zip(outer, marked, inner)]
    if not 5 < ways(shape) - h * log2(p) < 9.96: return
    mean = 2 ** (ways(shape) - h * log2(p))
    frequency = [x / N / s if x else 0 for x, s in zip(shape, sizes)]
    rough = -sum(x * log2(f) for x, f in zip(shape, frequency) if x) - h * log2(p)
    collision = sum(s * f * f for s, f in zip(sizes, frequency))
    zeta, w = up(collision if usual == 0 else 1 - frequency[1] ** 2, 3), (N - h - N // 5 - 130) // 2
    s = next(s for s in range(10, 40) if N * log2(1 + up(sqrt(N * collision ** s), 3)) - w + 1 + s * rough < -10)
    base = ways(outer) + ways(inner) - ways(shape) + log2((p - 1) * 0.97 * 0.999 ** (d + t) * hint) - (t + 1) * log2(p)
    top = floor((mean + 2 - 2 * s - sqrt((2 * mean + 1) / 0.49)) / 2)
    for r in range(max(1, top - 12), top + 1):
        gap = floor(10 * (mean + 2 - 2 * s - 2 * r)) / 10
        high = ceil(mean + gap - 1)
        for L in range(int((high - r) / 1.8), int((high - r) / 1.8) + 6):
            left = 0.4959 - (2 * mean + 1) / gap ** 2 - 0.287 ** L * 2 ** (high - r)
            if log2(comb(2 * L * L, s)) + 122 > P: continue
            for faint in {r // 16, r // 8, r // 4, r // 2}:
                if (share := left / 2 * (faint + 1) / mean - 2 ** -20) <= 0: continue
                for theta in (0.1, 0.3, 0.5, 0.7, 0.8, 0.9):
                    root = up(sqrt(1.0051 * (1.10001 / p) ** (d + t) / (1 - theta) ** 2 / share))
                    price = up(10.601 * L * 2 ** (-P - base / 2) / sqrt((r + 1 - faint) * theta))
                    if root <= 1: yield root, price, (
                        f"  {{ outer := !{outer}, marked := !{marked}, d := {d}, t := {t}, P := {P}, L := {L}, high := {high}, r := {r}, faint := {faint},\n"
                        f"    s := {s}, w := {w}, usual := {usual}, ζ := {zeta}, spread := {up(sqrt(N * collision ** s), 3)}, gap := {gap}, θ := {theta}, "
                        f"root := {root}, price := {price} }}").replace("e-0", "e-")


def choose(K, n, k, sizes, inner, usual, hint, weight):
    found = []
    for N, h, P in TRIPLES:
        g = N - K - n
        t = k + g - h - 1
        for odd in range(K + 1) if 0 <= g < 40 and 0 <= t < 14 else []:
            marked = [0, 0, 0, odd]
            marked[usual] = K - odd
            for d in range(4): found += plans(N, h, P, sizes, inner, [0, 0, 0, g], marked, d, t + d, usual, hint)
    best = []
    for x in sorted(found):
        if not best or x[1] < 0.99 * best[-1][1]: best.append(x)
    def bound(x, y): return 2.06 * y[0] ** 2, 1.03 * p * (x[1] + x[0] * y[1]) * 2 ** 283
    x, y = min(((x, y) for x in best for y in best), key=lambda z: 0.5 * bound(*z)[0] + bound(*z)[1])
    print(y[2] + ",\n" + x[2] + "\ntau and sigma:", bound(x, y), "in a run:", [weight * b for b in bound(x, y)])


(n, excess), (last, last_excess) = ROUNDS[0], ROUNDS[-1]
choose(8, n, (n + 8 - abs(excess)) // 2, [0, 2, 0, 51], [0, n, 0, 0], 1, 1, 0.5)
choose(12, last, (last + 8 - last_excess) // 2 + 4, [1, 2, 2, 48], [last - 2042, 2010, 32, 0], 0, p ** -2, 63360)
