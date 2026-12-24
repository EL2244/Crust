"""Chooses the parameters of a tolerant pass and its chain, for certificate.py. Nothing here is trusted.

The functions repeat in floating point what Lean computes exactly in Fingerprint/Trees.lean, Fingerprint/Chain.lean and
Pass/Parameters.lean, and use the same letters. A local search then makes the distinguisher that is refuted as large as it can.

A state of the search is a list of dictionaries. The first is for the pass: its error is 2^(-m/2), and between two steps there are
n repetitions and a share 2^(-b/4) of bad images. Each of the others is for one step of the chain; see level().
"""
from collections import namedtuple
from functools import cache
from math import ceil, floor, isfinite, lgamma, log, log2, sqrt
from random import Random

Result = namedtuple("Result", "text beta size state")
p = 53
LARGE_COST = 2.0 ** 80


def lg_factorial(n): return lgamma(n + 1) / log(2)
def lg_choose(n, k): return lg_factorial(n) - lg_factorial(k) - lg_factorial(n - k)
def trials(lg_index): return 1.5709 * 2 ** (lg_index / 2) + 1
def small_cost(v): return 2 ** 22 * (v + 1) ** 2
def test_gates(s, w, length): return s * (w + 1) * (length + 7e7)


def tests(bits, w):
    """The number of swap tests against w references that bring the error down to 2^-bits."""
    return max(1, ceil(bits / log2(w + 1)))


def tail(count, k, chance, bits):
    """Chernoff's bound shows that k or more of count events occur with probability at most 2^-bits."""
    if not count * chance < k < count: return False
    return k * log2(k / count / chance) + (count - k) * log2((count - k) / count / (1 - chance)) >= bits + 1e-6


def least(low, high, holds):
    """Bisection. The result is None if the condition fails at high."""
    if low > high or not holds(high): return None
    while low < high:
        middle = (low + high) // 2
        low, high = (low, middle) if holds(middle) else (middle + 1, high)
    return low


def whole(lg, digits=10):
    """A round number just below 2^lg, and how Lean writes it."""
    shift = max(0, floor(lg) - digits)
    leading = floor(2 ** (lg - shift))
    return leading << shift, f"{leading} <<< {shift}"


# The pass

@cache
def limits(N, H):
    """The rows on which a code is stored, and the wrong images that the dual distance tolerates."""
    def zeros(k): return least(1, N - 1, lambda z: tail(N, z, 1 / p, 21 + (k + 1) * log2(p)))
    return zeros(H), (N - zeros(N - H)) // 2


@cache
def cheapest_pass(N, H, u, ambiguous, m):
    """For a share ambiguous / 100000 of ambiguous coordinates: the ratio of gates to size, and then S, S0, r, A, E0, E1."""
    c, E1, bits, x = N - u, limits(N, H)[1], log2(4 * m * m + 1), ambiguous / 1e5
    E0 = 0
    while True:
        S0 = least(max(E0 + 3, H - u), c, lambda s: tail(u + s, u + s - E0 - 2, 1 / p, 21 + bits + (H + 1) * log2(p)))
        needed = S0 and least(0, S0 - 2, lambda e: tail(S0, e + 1, x, bits))
        if needed is None: return None
        if needed <= E0: break
        E0 = needed
    found = None
    for r in range(1, 7):
        if found and r * S0 * (2.2 * sqrt(c) + 16) * 4.005 > found[0]: break
        for A in range(2, 6):
            wrong = (1 - 0.40001 ** r) * 3 / 7 ** A
            S = least(S0, c, lambda s: tail(s, s + 1 - S0, 0.40001 ** r + wrong, bits))
            if S and tail(S, min(E1, S - 2) + 1, x + wrong, bits):
                candidate = (S * r * (2.2 * sqrt(c) + 14.01 + 1.01 * A) * 4.005, S, S0, r, A, E0, min(E1, S - 2))
                found = min(found or candidate, candidate)
    return found


def largest_beta(N, H, u):
    """About the largest share of bad pairs that a chain of one step tolerates."""
    return 0.48 * (least(1, 60000, lambda x: not cheapest_pass(N, H, u, x, 2 ** 13)) - 1) / 1e5 / (N - u)


# The chain

def cosets(bill, lg_index, v, w, spare, a, length):
    """StateBill.cosets, and the two numbers that the tree records for it."""
    k, r, P, R, error = bill
    s, t = tests(lg_index + spare, w), trials(lg_index)
    gates = t * (R + (k + s) * a + test_gates(s, w, length) + 64 * small_cost(v))
    error = sqrt(error * error + 2 ** (2 - lg_index)) + 2 ** (log2(t) - s * log2(w + 1) / 2)
    return (k + s, r + s * w, P, gates, error), f"{s - 1} {w}"


def tree(v, q, a, length):
    """Tree.bill, and the tree."""
    nothing = (0,) * 5
    if v < 10:
        n = next((n for n in range(15) if lg_factorial(v) + lg_factorial(n) >= q["x1"] + 2), 15)
        lg_index, w = lg_factorial(v) + lg_factorial(n), q["w1"]
        s, t = tests(lg_index + q["x1"], w), trials(lg_index)
        gates = t * (s * a + test_gates(s, w, length) + 65 * LARGE_COST)
        return (s, s * w, 0, gates, 2 ** (1 - lg_index / 2) + t / (w + 1) ** (s / 2)), f".padded {v} {n} {s - 1} {w}"
    if not q["v1"]:
        bill, text = cosets(nothing, lg_factorial(v), v, q["w1"], q["x1"], a, length)
        return bill, f".leaf {v} {text}"
    v1, a1 = q["v1"], 2 ** 12 * (v + 1) ** 2 + a
    (k1, r1, _, R1, error1), first = cosets(nothing, lg_factorial(v1), v1, q["w2"], q["x1"] + 18, a1, length)
    copies = k1 + 1
    (k2, r2, _, R2, error2), second = cosets(nothing, lg_factorial(v - v1), v - v1, q["w3"], q["x1"], copies * a1, copies * length)
    each = 2 * R1 + copies * a1 + 2 * small_cost(v1)
    product = (r1 + k2 * copies + k1, r1 + r2 * copies, r2 * each, k2 * each + R2 + k1 * a1 + R1,
               (2 * sqrt(r2) + 2 * sqrt(k2) + 1) * error1 + error2)
    bill, text = cosets(product, lg_choose(v, v1), v, q["w1"], q["x1"], a, length)
    return bill, f".node (.leaf {v1} {first}) (.leaf {v - v1} {second}) {text}"


def step(N, rows, c, v, q, P, R, error):
    """Step.bill, and the step. P and R are complex: the real part is a constant, and the imaginary part counts runs of the pass."""
    a, length, lg_index = 128 * rows * (v + 1) ** 2, 6 * N * rows, lg_choose(c + v, v)
    (k, r, P2, R2, error2), tree_text = tree(v, q, a, length)
    L, list_text = whole(q["L"] / 16)
    if log2(L) > lg_index - 1: raise OverflowError
    def fingerprints(count): return P + count * (2 * R + 5 * LARGE_COST)
    if not q["nested"]:
        P, R, error = fingerprints(r) + P2, fingerprints(k) + R2 + R + 2 * LARGE_COST, (2 * sqrt(r) + 2 * sqrt(k) + 1) * error + error2
        k = r = P2 = R2 = error2 = a = 0
    w = q["w"]
    s = tests(log2(L) + q["x"], w)
    k, r, L = k + s, r + s * w, float(L)
    trial = (2 * sqrt(k) + 1) * error + 2 * sqrt((2 * sqrt(r) * error + error2) ** 2 + 2 ** (log2(L) - s * log2(w + 1)))
    comparison = P2 + R2 + s * a + test_gates(s, w, length) + 2 ** 22
    return (L * (fingerprints(r) + LARGE_COST) + 4 * LARGE_COST,
            trials(lg_index - log2(L)) * (fingerprints(k) + R + 71 * LARGE_COST + L * (2 * comparison + 2 ** 28)) + 3 * LARGE_COST,
            1.002 * (trial ** 2 + 2 ** (2 + log2(L) - lg_index)),
            f"{tree_text}, {'true' if q['nested'] else 'false'}, {list_text}, {s - 1}, {w}")


def evaluate(N, H, exponent, u, beta, state):
    """A score, which is about the logarithm of the size that is refuted, and the numbers. If a condition fails, the score is negative."""
    top, *levels = state
    rows, c, m = limits(N, H)[0], N - u, round(2 ** (top["m"] / 2))
    bad = max(1, round(1e5 * 2 ** (-top["b"] / 4)))
    P, R, error, share, texts = 0, 2.0 ** 141 + 1j, 1 / m, 1, []
    try:
        for i, q in enumerate(levels):
            last = i + 1 == len(levels)
            v = N - c if last else q["v"]
            if v < 1 or q["v1"] >= v: raise OverflowError
            P, R, failure, text = step(N, rows, c, v, q, P, R, error)
            c += v
            texts.append(f"⟨{text}, 0, 0⟩" if last else f"⟨{text}, {top['n'] - 1}, {bad} / 100000⟩")
            if not last:
                P, R = top["n"] * (P + LARGE_COST), top["n"] * (R + 6 * LARGE_COST)
                error, share = 1.002 * (bad / 1e5 + failure) ** (top["n"] / 2), bad / 1e5
        total = 1.002 * (P + R)
        if not (isfinite(total.real) and isfinite(total.imag) and isfinite(failure)): raise OverflowError
    except OverflowError:
        return -1e9, None
    penalty = (100 + log2(total.real) - exponent if total.real >= 2.0 ** exponent else 0) + (100 + log2(failure) if failure > 0.45 else 0)
    x = (N - u) * float(beta) / max(1e-9, (0.4998 - min(failure, 0.45)) * share - 2e-5)
    ambiguous = ceil(1.005 ** ceil(log(max(1, x * 1e5), 1.005) + 1e-9))
    found = ambiguous < 60000 and cheapest_pass(N, H, u, ambiguous, m)
    if not found: penalty += 50 + log2(x) + top["m"] / 500
    if penalty: return -penalty, None
    lg_size = min(397, log2((2.0 ** exponent - total.real) / total.imag / found[0]))
    return lg_size - x / 1000, (lg_size, rows, found[1:], m, ambiguous, texts)


# The search

def level(v, c, lg_gates, nested, L=None, v1=None):
    """A first guess for a step that frees v coordinates. Its list has 2^(L/16) entries, and its tree splits off v1 coordinates.

    Each w is a number of references and each x a number of spare bits: without an index for the list, and with one for the tree."""
    if not L: L = max(1, int(16 * min(lg_choose(c + v, v) / 3 - 3, lg_gates - 40 - (lg_factorial(v) / 2 if nested else 0))))
    if v1 is None: v1 = 0 if nested or lg_factorial(v) / 2 + 50 < lg_gates else v // 2
    return dict(nested=nested, v=v, L=L, w=7, x=14, w1=7, x1=14 if nested else 30, v1=v1, w2=31, w3=31)


def adjustable(i, state):
    if i == 0: return ("m", "b", "n") if len(state) > 2 else ("m",)
    return ("L", "w", "x", "w1", "x1") + (("v1", "w2", "w3") if state[i]["v1"] else ())


def climb(problem, state):
    """Changes one number at a time, for as long as that helps."""
    value = evaluate(*problem, state)
    for _ in range(15):
        before = value[0]
        for i in range(len(state)):
            for key in adjustable(i, state):
                for sign, far in ((1, True), (-1, True), (1, False), (-1, False)):
                    while True:
                        old = state[i][key]
                        new = old + sign * (1 if not far else 8 if key == "L" else max(2, old // 4) if key[0] == "w" else 4)
                        if new < 1 or key != "L" and new > (120 if key == "m" else 255): break
                        changed = [*state[:i], {**state[i], key: new}, *state[i + 1:]]
                        attempt = evaluate(*problem, changed)
                        if attempt[0] <= value[0] + 1e-5: break
                        value, state = attempt, changed
        if value[0] < before + 2e-3: break
    return value, state


def anneal(problem, value, state, moves):
    rng, score, here = Random(1), value[0], state
    for k in range(moves):
        changed = [{**q} for q in here]
        for _ in range(rng.choice((1, 1, 2, 3))):
            i = rng.randrange(len(changed))
            key = rng.choice(adjustable(i, changed))
            old = changed[i][key]
            reach = 12 if key == "L" else max(1, old // 3) if key[0] == "w" else 1 if key in ("n", "v1") else 4
            new = old + rng.choice((-1, 1)) * rng.randint(1, reach)
            changed[i][key] = max(1, new if key == "L" else min(new, 120 if key == "m" else 255))
        attempt = evaluate(*problem, changed)
        if attempt[0] > score + 0.03 * (1 - k / moves) ** 2 * log(rng.random()): score, here = attempt[0], changed
        if attempt[0] > value[0]: value, state = attempt, changed
    return value, state


def best(N, H, P, u, beta, start=None, effort=0):
    """A record for which Lean should find that Pass.fits 53 N H P u beta holds, or None.

    start is the state of a result for similar sizes, and effort is a number of annealing moves."""
    problem = (N, H, P, u, beta)
    starts = [[dict(m=26 if nested else 40, b=1, n=1), level(u, N - u, 330, nested)]
              for nested in (True, False) if (u <= 70 if nested else u >= 45)]
    starts += [[dict(m=28, b=22, n=9), level(v, N - u, 330, True), level(u - v, N - u + v, 340 + lg_choose(N, v) / 3, False)]
               for v in (1, 2, 3, *range(4, 42, 2)) if u > 110]
    value, state = max((climb(problem, s) for s in ([start] if start else starts)), key=lambda x: x[0][0])
    for move in (1, -1):  # moving a coordinate between two steps shifts both lists
        while len(state) > 2 and state[1]["v"] + move > 0:
            top, first, second = state
            attempt, changed = climb(problem, [top, {**first, "v": first["v"] + move, "L": max(1, first["L"] + 44 * move)},
                                               {**second, "L": second["L"] - 16 * move}])
            if attempt[0] <= value[0] + 1e-3: break
            value, state = attempt, changed
    if not value[1]: return None
    (_, (lg_size, rows, numbers, m, ambiguous, texts)), state = anneal(problem, value, state, effort)
    size, size_text = whole(lg_size)
    return Result(f"⟨{rows}, {', '.join(map(str, numbers))}, {m}, {ambiguous} / 100000, {size_text}, [{', '.join(texts)}]⟩", beta, size, state)
