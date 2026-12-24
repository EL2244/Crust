"""Searches for the numbers in EkexMemory/Numbers/Certificate/. Nothing here is trusted: Lean checks every entry.

Usage: python3 scripts/certificate.py PRICE [write], where PRICE is what a unit of tau is worth in units of sigma.
"""
import re, sys
from fractions import Fraction
from functools import cache
from math import ceil, comb, floor, log10, log2, sqrt
from pathlib import Path
sys.dont_write_bytecode = True
from inverters import best, largest_beta, level

ROOT = Path(__file__).resolve().parent.parent / "EkexMemory"
TEXT = (ROOT / "Definitions/Parameters.lean").read_text()
ROUNDS = [tuple(map(int, x)) for x in re.findall(r"\((\d+), (-?\d+)\)", TEXT.split("def eKEX402")[0])]
TRIPLES = [tuple(map(int, x)) for x in re.findall(r"\((\d+), (\d+), (\d+)\)", TEXT)]
PRICE = float(sys.argv[1]) if sys.argv[1:] else sys.exit(__doc__)
SIZE, INFINITE, ENTRY = 2 ** 283, 1e30, 8e-7  # an entry of the certificate must save this much


def rounded(x, direction, digits=3):
    e = floor(log10(x)) - digits + 1
    return float(f"{direction(x * (1 + 1e-9 if direction is ceil else 1 - 1e-9) / 10.0 ** e)}e{e}")


def up(x, digits=3): return rounded(x, ceil, digits)
def down(x, digits=3): return rounded(x, floor, digits)
def show(x): return re.sub(r"e\+?(-?)0*", r"e\1", f"{x:.6g}")
def forgetting(j, D): return 1.1 * (1 + 1.2 / 6 ** (j - 2)) / 53.0 ** min(D, 100)


@cache
def decay(c, H, bits):
    low, high = 1, min(c * 36 // 37 - 5, H)
    while high - low > 1:
        d = (low + high) // 2
        k = d + d // 53
        if 2 ** (bits + 1) * 53 ** (k + 2) * c ** c <= 53 ** H * d ** d * (c - d) ** (c - d) * comb(k, d): low = d
        else: high = d
    return low


def search(triple, u, two_steps):
    """Inverters for several shares of bad pairs: the share, the gap, and the record. Also the last chain of two steps."""
    N, H, P = triple
    most, found = largest_beta(N, H, u), []
    def attempt(share, start): return best(N, H, P, u, Fraction(show(down(share * most))), start)
    starts = [[dict(m=26 if nested else 40, b=1, n=1), level(u, N - u, 330, nested)] for nested in (True, False) if (u <= 68 if nested else 52 <= u <= 150)]
    if first := max(filter(None, (attempt(0.3, s) for s in starts)), key=lambda r: r.size, default=None):
        found += [first] + [attempt(share, first.state) for share in (0.03, 0.6, 0.9)]
    for share in (0.001, 0.005, 0.02, 0.08, 0.25) if u >= 138 else []:
        if (r := attempt(share, two_steps or [dict(m=28, b=22, n=9), level(5, N - u, 330, True), level(u - 5, N - u + 5, 360, False)])) and len(r.state) > 2: found, two_steps = found + [r], r.state
    return [(float(r.beta), up(SIZE / r.size, 4), r.text) for r in found if r], two_steps


INVERTERS, top, two_steps = {}, 30, None
for triple in sorted(TRIPLES, key=lambda t: t[2]):
    table = INVERTERS[triple] = {}
    for move, stop in ((1, lambda y: y > 0.002), (-1, lambda y: y < 1e-12)):
        u, start = top if move == 1 else min(table) - 1, two_steps
        while u >= 9:
            table[u], start = search(triple, u, start)
            gap = min((x[1] for x in table[u]), default=1)
            if 1e-6 < gap < 0.1: two_steps = start
            if stop(gap): break
            u += move * (3 if gap < 1e-8 and move == -1 else 1)
    top = max(u for u in table if any(x[1] < 0.1 for x in table[u]))
    print(triple, min(table), top, flush=True)


@cache
def lifts(N, h, marked):
    found = []
    for n, H, P in TRIPLES:
        D = n - H - (N - h)
        s = H - h - D
        if D >= 1 and 0 <= s <= N - 2 * h:
            u = min((u for u in INVERTERS[n, H, P] if u >= 2 * D + s + max(marked, 2 - s)), default=None)
            found += [(forgetting(u - 2 * D, D) / 0.99 / beta, y, (n, H, P, u, beta, text), u - 2 * D - s)
                      for beta, y, text in INVERTERS[n, H, P].get(u, [])]
    kept = []
    for x in sorted(found, key=lambda x: (x[1], x[0])):
        if not kept or 1e-18 < kept[-1][0] > x[0]: kept.append(x)
    return kept


@cache
def layer(N, h, marked, root, a=1, b=1):
    """The least y such that b * y bounds a gap that is not as rare as a * root ** 2."""
    q = a * root ** 2
    found = min(((x[1] / sqrt(1 - sqrt(x[0] / q)), x) for x in lifts(N, h, marked) if x[0] < 0.999 * q), default=None)
    if not found: return None
    need, y, use, j = found[1]
    t = min(0.99, down(sqrt(1 - sqrt(need / q))))
    return (use, j, root, t, up(y / t / b))


ROOTS = [down(2 ** (-i / 4)) for i in range(8, 72)]


@cache
def layers(N, h, marked, top, price, a=1, b=1):
    paths = [(top, 0, ())]
    for root in ROOTS:
        if root < top and (entry := layer(N, h, marked, root, a, b)):
            s, total, path = min(paths, key=lambda x: x[1] + x[0] * entry[4])
            paths.append((root, total + s * entry[4] + ENTRY, path + (entry,)))
    root, total, path = min(paths, key=lambda x: x[1] + price * x[0] ** 2)
    return root ** 2, total - ENTRY * len(path), path


def cores(N, h, marked, pairs):
    for n, H, P in TRIPLES:
        s = n - N
        j = min((u - s for u in INVERTERS[n, H, P] if u - s >= marked), default=0)
        if s != H - h or s < 0 or j < 9: continue
        if s == 0 and 2 * h == N: mixing = 0
        elif s == 0 and 2 < 2 * pairs + 2 <= j: mixing = forgetting(j - 2 * pairs, pairs)
        elif 2 < s < 30 and 2 * H + j + 10 <= N: mixing = 1.22 * 0.066 ** (s % 2) / 53 ** (s // 2 * 2)
        else: continue
        d = decay(N - j, N - h, 130)
        kappa = 0.9998 * d / (N - j)
        k = down(sqrt(1.74 * kappa))
        q, above, path = layers(N - j + 1, h - j + 1, 2, 0.354, 2 * PRICE, k * k, k / 2)
        quantiles = [x for root in ROOTS[10:60] if (x := layer(N - j + 1, h - j + 1, 2, root))]
        found = (INFINITE,)
        for beta, y, text in INVERTERS[n, H, P][j + s]:
            for t in (0.01, 0.03, 0.06, 0.1, 0.15, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 0.96, 0.99):
                room = 0.99 * beta * (0.999 - t * t) ** 2
                for x in quantiles + [x for f in (0.99, 0.9) if (x := layer(N - j + 1, h - j + 1, 2, down(sqrt(1.96 * kappa * room * f))))]:
                    omega = x[2] ** 2 / 1.96 / kappa * 1.002
                    if omega < min(room, 0.001):
                        share = max(mixing / (room - omega), 1e-10)
                        found = min(found, (y / t + 2.001 * x[4] / x[2] + 2 * PRICE * share, share, omega, t, y, (n, H, P, j + s, beta, text), x))
        if found[0] < 1:
            _, share, omega, t, y, use, x = found
            yield (2 * (up(share) + q) + 1e-17, up(y / t) + 2.001 * x[4] / x[2] + above, j, path, (use, up(share), down(omega, 4), t, up(y / t), d, k, x))


def bounds(N, h, first, pairs, weights):
    """One argument for each number of marked coordinates, unless the next one is nearly as good."""
    chosen = []
    for i in reversed(range(8)):
        q, total, path = layers(N, h, first + i, 1, 2 * PRICE)
        found = min([(2 * q, total, first + i, path, None), *cores(N, h, first + i, pairs)], key=lambda x: x[1] + PRICE * x[0])
        if not chosen or found[1] + PRICE * found[0] + 3 * ENTRY / sum(weights[:i + 1]) < chosen[0][1] + PRICE * chosen[0][0]: chosen.insert(0, found)
    used = [next(x for x in chosen if first + i <= x[2]) for i in range(8)]
    return *(sum(w * x[k] for w, x in zip(weights, used)) for k in (0, 1)), [x for x in chosen if x in used]


def solve():
    for f in (lifts, layer, layers): f.cache_clear()
    steps, tau, sigma = [], 0, 0
    for r, ((n, x), (n2, x2)) in enumerate(zip(ROUNDS, ROUNDS[1:])):
        added, punctured = max(0, max(0, -x) - max(0, -x2)), max(0, max(0, x2) - max(0, x))
        aside, joined = max(0, n - n2), max(0, n2 - n)
        pairs = min((added + aside - joined - punctured) // 2, max(0, added - joined - punctured) // 2)
        bob = bounds(n + 8 + added, (n + 8 - abs(x)) // 2 + added, added + aside, pairs, [5] + [1] * 7)
        N, h = n2 + 8, (n2 + 8 - abs(x2)) // 2
        alice, length = bounds(N, h, 0, 0, [1] * 8), 8 * ((N - h + 6) // 7) + 256
        q, total, walk = layers(N + 2, h + 1, 1, 1, 11.4 * PRICE, 1, 1 / length)
        weight = 2.5 if r == len(ROUNDS) - 2 else 0.5
        sums = [up(v, 4) for v in (bob[0], bob[1], alice[0] + 11.4 * q + 8e-7, alice[1] + total)]
        tau, sigma = tau + sums[0] + weight * sums[2], sigma + sums[1] + weight * sums[3]
        steps.append((bob[2], alice[2], walk, sums))
    print("tau", tau, "sigma", sigma, "largest", sorted(((round(1e6 * x[3][k]), r, k) for r, x in enumerate(steps) for k in range(4)), reverse=True)[:24], flush=True)
    return steps


def state_of(text, u):
    """A starting point for the search, from a record for a nearby number of marked coordinates."""
    m, found = int(text.split(", ")[7]), re.findall(r"⟨\.(leaf|padded|node \(.leaf) (\d+)[^,]*, (true|false), (\d+) <<< (\d+), \d+, (\d+), (\d+), (\d+)", text)
    steps = [level(int(v) if kind[0] != "n" else u, 0, 0, nested == "true", max(1, round(16 * (log2(int(L)) + int(e)))), int(v) if kind[0] == "n" else 0) | dict(w=int(w))
             for kind, v, nested, L, e, w, _, _ in found]
    return [dict(m=round(2 * log2(m)), b=max(1, round(-4 * log2(max(1, int(found[0][7])) / 1e5))), n=int(found[0][6]) + 1)] + steps


def refine(steps, done):
    """Looks harder at the inverters that cost most, and at those for slightly fewer marked coordinates."""
    weights = {}
    def note(use, weight): weights[use] = weights.get(use, 0) + weight
    for bob, alice, walk, _ in steps:
        for path, top in [(x[3], 0.354 if x[4] else 1) for x in bob + alice] + [(walk, 1)]:
            for x in path: note(x[0], top * x[4]); top = x[2]
        for core in (x[4] for x in bob + alice if x[4]):
            for use in (core[0], core[7][0]): note(use, core[4] + 2 * core[7][4] / core[7][2])
    for (N, H, P, u, beta, text), weight in weights.items():
        table = INVERTERS[N, H, P]
        wanted = [(v, beta, 0) for v in (u - 1, u - 2) if weight > 1e-7 and v >= 9 and not any(0.9 < x[0] / beta < 1.1 for x in table.get(v, []))]
        wanted += [(u, f * beta, 2500) for f in (0.7, 1, 1.3) if weight > 4e-6]
        most = largest_beta(N, H, u)
        wanted += [(v, f * most, 1) for f in (0.02, 0.3, 0.6, 0.85, 1) for v in (u, u - 1) if weight > 2e-6 and text.count("⟨") == 2]
        for v, share, effort in wanted:
            if (key := (N, H, v, round(8 * log2(share)), effort)) in done: continue
            done.add(key)
            if r := best(N, H, P, v, Fraction(show(down(1.0001 * share))), state_of(text, v), effort):
                table.setdefault(v, []).append((float(r.beta), up(SIZE / r.size, 4), r.text))


steps, done = solve(), set()
for _ in range(3):
    refine(steps, done)
    steps = solve()

uses = {}
def inverter(use): return f"use{uses.setdefault(use, len(uses))}"
def entry(x): return f"⟨{inverter(x[0])}, {x[1]}, " + ", ".join(map(show, x[2:])) + "⟩"
def entries(path): return "[" + ", ".join(map(entry, path)) + "]"


def argument(x):
    if not (c := x[4]): return f"⟨{x[2]}, none, {entries(x[3])}⟩"
    return f"⟨{x[2]}, some ⟨{inverter(c[0])}, " + ", ".join(map(show, c[1:7])) + f", {entry(c[7])}⟩,\n      {entries(x[3])}⟩"


def write(name, imports, title, lines):
    (ROOT / "Numbers/Certificate").mkdir(parents=True, exist_ok=True)
    (ROOT / f"Numbers/Certificate/{name}.lean").write_text(
        "".join(f"import EkexMemory.Numbers.{i}\n" for i in imports) + f"\n/-! # {title}\n\nWritten by scripts/certificate.py. -/\n\n"
        + "noncomputable section\nnamespace EkexMemory.Numbers\n\n" + "\n".join(lines) + "\n\nend EkexMemory.Numbers\n")


if "write" in sys.argv:
    for part in range(6):
        rounds, lines, known = range(13 * part, 13 * part + 13), [], len(uses)
        for r in rounds:
            bob, alice, walk, sums = steps[r]
            lines += [f"def round{r} : Round where", f"  number := {r}", "  bob := [\n    " + ",\n    ".join(map(argument, bob)) + "]",
                      "  alice := [\n    " + ",\n    ".join(map(argument, alice)) + "]", "  walk := " + entries(walk),
                      f"  turn := ({show(sums[0])}, {show(sums[1])})", f"  origin := ({show(sums[2])}, {show(sums[3])})", "  valid := by decide +kernel", ""]
        lines.append(f"def rounds{part} : List Round :=\n  [" + ", ".join(f"round{r}" for r in rounds) + "]")
        write(f"Rounds{part}", [f"Certificate.Inverters{i}" for i in range(part + 1)] + ["Checks"], f"The masks of rounds {rounds[0]} to {rounds[-1]}", lines)
        write(f"Inverters{part}", ["Uses"], f"The inverters that are first used in rounds {rounds[0]} to {rounds[-1]}",
              [f"def use{i} : Use := ⟨{n}, {H}, {P}, {u}, {show(beta)},\n  {text}, by decide +kernel⟩" for (n, H, P, u, beta, text), i in uses.items() if i >= known])
    print(len(uses), "inverters")
