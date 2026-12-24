"""Searches for the numbers in EKEX/Numbers/Certificate/. Nothing here is trusted: Lean checks every entry.

Usage: python3 scripts/certificate.py PRICE [write], where PRICE is what a unit of tau is worth in units of sigma.
The files in that folder have PRICE 0.3.
"""
import re, sys
from fractions import Fraction
from functools import cache
from math import asin, ceil, comb, floor, log10, sqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent / "EKEX"
TEXT = (ROOT / "Definitions/Parameters.lean").read_text()
ROUNDS = [tuple(map(int, x)) for x in re.findall(r"\((\d+), (-?\d+)\)", TEXT.split("def eKEX")[0])]
TRIPLES = [tuple(map(int, x)) for x in re.findall(r"\((\d+), (\d+), (\d+)\)", TEXT)]
PRICE = float(sys.argv[1]) if sys.argv[1:] else sys.exit(__doc__)
INFINITE = 1e30


def rounded(x, direction, digits=3):
    e = floor(log10(x)) - digits + 1
    return float(f"{direction(x * (1 + 1e-9 if direction is ceil else 1 - 1e-9) / 10.0 ** e)}e{e}")


def up(x, digits=3): return rounded(x, ceil, digits)
def down(x, digits=3): return rounded(x, floor, digits)
def show(x): return re.sub(r"e\+?(-?)0*", r"e\1", f"{x:.6g}")
def forgetting(j, D): return 1.1 * (1 + 1.2 / 6 ** (j - 2)) / 37.0 ** min(D, 100)


@cache
def decay(c, H, bits):
    low, high = 1, min(c * 36 // 37 - 5, H)
    while high - low > 1:
        d = (low + high) // 2
        k = d + d // 37
        if 2 ** (bits + 1) * 37 ** (k + 2) * c ** c <= 37 ** H * d ** d * (c - d) ** (c - d) * comb(k, d): low = d
        else: high = d
    return low


@cache
def method(R, B):
    """The cheapest inverter that tolerates B bad candidates, if they become rarer by the factor R / 1000."""
    r, found = R / 1000, []
    psi = 0.5001 / max(0.9998 - B / (1 - r), 1e-9)
    if psi < 0.97:
        psi = up(psi, 4)
        x = round(asin(sqrt(psi)), 3)
        while max(x - x ** 3 / 6, 1 - (1.5708 - x) ** 2 / 2) ** 2 < psi + 1e-8: x = round(x + 0.001, 3)
        found.append((R, B, 0, 10 ** 8, 1e-4, 0.993, x, psi, up(x / sqrt(0.993), 4)))
    for x in (1.7, 1.9, 2.1, 2.3, 2.55):
        psi = min(0.95, down(0.9999 - (1 - (x - 1.5708) ** 2 / 2 + (x - 1.57) ** 4 * 5 / 96) ** 2 / x ** 2, 4))
        for b in range(2, 100, 2):
            share = 0.9999 - 0.5001 / psi - B * r ** b / (1 - r)
            if share < 0.02 or B * r ** b < 1e-5: continue
            share = down(share)
            X, w = ceil(1000.001 * B / share), 0.993 * 0.9974 ** b
            for i in range(b): w /= 1 + X / 1000 * r ** i
            if w > 1e-200: found.append((R, B, b, X, share, down(w), x, psi, up(x / sqrt(down(w)))))
    return min(found, key=lambda m: m[8] * (211 + 8.08 * m[2]), default=None)


RATES = sorted({1000 - floor(100 * 1.025 ** i) for i in range(-8, 56)})
TOLERANCES = [down(2 ** (i / 4), 2) for i in [*range(-44, -20, 4), *range(-20, 8), *range(8, 44, 3)]]


@cache
def inverters(triple, u):
    """For each method: the share of bad pairs that it tolerates, and the gap that it needs."""
    n, H, P = triple
    R = min(R for R in RATES if 1 - 0.99997 * decay(n - 8, H, 150) / (n - 8) < R / 1000)
    L = 27 * ((n + 142 - u) // 16)
    z, root, found = 0.6 * L + 2, n // 130 + 33, []
    guesses = sqrt(min(Fraction((2 * n + 1 - u) ** u, 2 ** u * 4 ** (P - 154)), 1))
    for B in TOLERANCES if guesses < 1e-9 else []:
        m = method(R, B)
        if not m: continue
        factor = 1.002 * 2.002 / 0.998 * m[8] * guesses
        coins = 8.08 * m[2] * n + 2.201 * (10 / 9 * z * (z / root + root) / 2 + 6800) + 14.1 * L
        left = 1 - factor * 3600 * (4.1 * m[2] * n + 9 * L + 1)
        if left > 0 and (y := max(factor * coins / 0.4999 / left, 1e-15)) < 0.00054: found.append((B / n, y, m))
    return [x for i, x in enumerate(found) if all(x[1] < later[1] for later in found[i + 1:])]


@cache
def lifts(N, h, marked):
    found = []
    for n, H, P in TRIPLES:
        D = n - H - (N - h)
        s = H - h - D
        j = max(marked, 2 - s, 8 - 2 * D - s)
        if D >= 1 and 0 <= s <= N - 2 * h and 2 * D + s + j < 300:
            found += [(forgetting(j + s, D) / 0.99 / beta, y, (n, H, P), m, j) for beta, y, m in inverters((n, H, P), 2 * D + s + j)]
    best = []
    for x in sorted(found, key=lambda x: (x[1], x[0])):
        if not best or 1e-18 < best[-1][0] > x[0]: best.append(x)
    return best


def layer(N, h, marked, root, a=1, b=1):
    """The least y such that b * y bounds a gap that is not as rare as a * root ** 2."""
    q = a * root ** 2
    best = min(((x[1] / sqrt(1 - sqrt(x[0] / q)), x) for x in lifts(N, h, marked) if x[0] < 0.999 * q), default=None)
    if not best: return None
    need, y, triple, m, j = best[1]
    t = min(0.99, down(sqrt(1 - sqrt(need / q))))
    return (triple, m, j, root, t, up(y / t / b))


ROOTS = [down(2 ** (-i / 6)) for i in [*range(12, 30, 2), *range(30, 72), *range(72, 104, 2)]]


@cache
def layers(N, h, marked, top, price, a=1, b=1):
    paths = [(top, 0, ())]
    for root in ROOTS:
        if root < top and (entry := layer(N, h, marked, root, a, b)):
            s, total, path = min(paths, key=lambda x: x[1] + x[0] * entry[5])
            paths.append((root, total + s * entry[5] + 3e-9, path + (entry,)))
    root, total, path = min(paths, key=lambda x: x[1] + price * x[0] ** 2)
    return root ** 2, total - 3e-9 * len(path), path


def cores(N, h, j, pairs):
    for n, H, P in TRIPLES:
        s = n - N
        if s != H - h or s < 0 or j < 9: continue
        if s == 0 and 2 * h == N: mixing = 0
        elif s == 0 and 2 < 2 * pairs + 2 <= j: mixing = forgetting(j - 2 * pairs, pairs)
        elif 2 < s < 20 and 2 * H + j + 10 <= N: mixing = 1.22 * 0.066 ** (s % 2) / 37 ** (s // 2 * 2)
        else: continue
        d = decay(N - j, N - h, 130)
        kappa = 0.9998 * d / (N - j)
        k = down(sqrt(1.74 * kappa))
        q, above, path = layers(N - j + 1, h - j + 1, 2, 0.354, 2 * PRICE, k * k, k / 2)
        quantiles = [x for root in ROOTS[9:60] if (x := layer(N - j + 1, h - j + 1, 2, root))]
        best = (INFINITE,)
        for beta, y, m in inverters((n, H, P), j + s):
            for t in (0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 0.96, 0.99):
                room = 0.99 * beta * (0.999 - t * t) ** 2
                for x in quantiles:
                    omega = x[3] ** 2 / 1.96 / kappa * 1.002
                    if omega < min(room, 0.001):
                        share = max(mixing / (room - omega), 1e-10)
                        best = min(best, (y / t + 2.001 * x[5] / x[3] + 2 * PRICE * share, share, omega, t, y, m, x))
        if best[0] < 1:
            _, share, omega, t, y, m, x = best
            yield (2 * (up(share) + q), up(y / t) + 2.001 * x[5] / x[3] + above, j, path,
                   ((n, H, P), m, up(share), down(omega, 4), t, up(y / t), d, k, x))


def bounds(N, h, first, pairs, weights):
    """One proof for each number of marked coordinates, unless the next one is nearly as good."""
    chosen, tau, sigma = [], 0, 0
    for i in (3, 2, 1, 0):
        q, total, path = layers(N, h, first + i, 1, 2 * PRICE)
        best = min([(2 * q, total, first + i, path, None), *cores(N, h, first + i, pairs)], key=lambda x: x[1] + PRICE * x[0])
        if not chosen or best[1] + PRICE * best[0] + 1e-8 < chosen[0][1] + PRICE * chosen[0][0]: chosen.insert(0, best)
        tau, sigma = tau + weights[i] * chosen[0][0], sigma + weights[i] * chosen[0][1]
    return tau, sigma, chosen


steps, tau, sigma = [], 0, 0
for r, ((n, x), (n2, x2)) in enumerate(zip(ROUNDS, ROUNDS[1:])):
    added, punctured = max(0, max(0, -x) - max(0, -x2)), max(0, max(0, x2) - max(0, x))
    aside, joined = max(0, n - n2), max(0, n2 - n)
    pairs = min((added + aside - joined - punctured) // 2, max(0, added - joined - punctured) // 2)
    bob = bounds(n + 4 + added, (n + 4 - abs(x)) // 2 + added, added + aside, pairs, (6, 2, 2, 2))
    N, h = n2 + 4, (n2 + 4 - abs(x2)) // 2
    alice, length = bounds(N, h, 0, 0, (1, 1, 1, 1)), 8 * ((N - h + 6) // 7) + 256
    q, total, walk = layers(N + 2, h + 1, 1, 1, 11.4 * PRICE, 1, 1 / length)
    weight = 1.5 if r == len(ROUNDS) - 2 else 0.5
    sums = [up(v, 4) for v in (bob[0] + 1e-15, bob[1], alice[0] + 11.4 * q + 8e-7, alice[1] + total)]
    tau, sigma = tau + sums[0] / 2 + weight * sums[2], sigma + sums[1] / 2 + weight * sums[3]
    steps.append((bob[2], alice[2], walk, sums))
print("tau", tau, "sigma", sigma)

methods = {}
def inverter(triple, m): return f"⟨size{TRIPLES.index(triple)}, method{methods.setdefault(m, len(methods))}⟩"
def entry(x): return f"⟨{inverter(x[0], x[1])}, {x[2]}, " + ", ".join(map(show, x[3:])) + "⟩"
def entries(path): return "[" + ",\n      ".join(map(entry, path)) + "]"


def proof(x):
    if not x[4]: return f"⟨{x[2]}, none, {entries(x[3])}⟩"
    c = x[4]
    return f"⟨{x[2]}, some ⟨{inverter(c[0], c[1])}, " + ", ".join(map(show, c[2:8])) + f",\n      {entry(c[8])}⟩,\n     {entries(x[3])}⟩"


def write(name, imports, title, lines):
    (ROOT / "Numbers/Certificate").mkdir(parents=True, exist_ok=True)
    (ROOT / f"Numbers/Certificate/{name}.lean").write_text(
        f"import {imports}\n\n/-! # {title}\n\nWritten by scripts/certificate.py. -/\n\nnoncomputable section\nnamespace EKEX.Numbers\n\n"
        + "\n".join(lines) + "\n\nend EKEX.Numbers\n")


if sys.argv[2:] == ["write"]:
    for part in range(4):
        rounds, lines = range(30 * part, 30 * part + 30), []
        for r in rounds:
            bob, alice, walk, sums = steps[r]
            lines += [f"def round{r} : Round where", f"  number := {r}", "  bob := [\n    " + ",\n    ".join(map(proof, bob)) + "]",
                      "  alice := [\n    " + ",\n    ".join(map(proof, alice)) + "]", "  walk := " + entries(walk),
                      f"  negation := ({show(sums[0])}, {show(sums[1])})", f"  origin := ({show(sums[2])}, {show(sums[3])})",
                      "  valid := by decide +kernel", ""]
        lines.append(f"def rounds{part} : List Round := [\n  " + ",\n  ".join(
            ", ".join(f"round{r}" for r in rounds[i:i + 10]) for i in (0, 10, 20)) + "]")
        write(f"Rounds{part}", "EKEX.Numbers.Certificate.Inverters", f"The masks of rounds {rounds[0]} to {rounds[-1]}", lines)
    write("Inverters", "EKEX.Numbers.Checks", "The sizes at which the assumption is used, and the methods of inverting",
          [f"def size{i} : Size := ⟨{n}, {H}, {P}, {decay(n - 8, H, 150)}, by decide +kernel⟩" for i, (n, H, P) in enumerate(TRIPLES)]
          + [""] + [f"def method{i} : Method := ⟨{m[0]}, {show(m[1])}, {m[2]}, {m[3]}, " + ", ".join(map(show, m[4:]))
                    + ", by decide +kernel⟩" for m, i in methods.items()])
    print(len(methods), "methods")
