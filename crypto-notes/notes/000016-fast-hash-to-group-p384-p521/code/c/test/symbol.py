#!/usr/bin/env python3
"""Tests of symbol.c.

  symbol.py cases           the inputs, for test/symbol.c and for the model in Lean
  symbol.py check PROGRAM   runs test/symbol.c on them; every line has to be what integers predict
  symbol.py small           the method with short groups on all inputs modulo small odd numbers
"""
import os, random, re, subprocess, sys
from math import gcd

P = {384: 2**384 - 2**128 - 2**96 + 2**32 - 1, 521: 2**521 - 1}
LIMBS, PASSES = {384: 7, 521: 9}, {384: 15, 521: 20}
W, VEIL = 2**64, 0x5555555555555555
HERE = os.path.dirname(os.path.abspath(__file__))
NOTE2 = HERE + "/../../../../000002-fast-p521-p384"


def step(c, f, g):
    if g & 1 and c >= 0:
        return -c, g, (g - f) // 2
    return c + 1, f, (g + (g & 1) * f) // 2


def jacobi(x, m):
    """The Jacobi symbol by reciprocity."""
    j = 1
    while x:
        while x % 2 == 0:
            x //= 2
            j = -j if m % 8 in (3, 5) else j
        j = -j if x % 4 == m % 4 == 3 else j
        x, m = m % x, x
    return j if m == 1 else 0


def group(N, c, f, g, s, t):
    """N steps on N + 1 bits with the marker 2^(2N + 2); the matrix comes from the steps on the long numbers."""
    a, b = f % 2 ** (N + 1), g % 2 ** (N + 1) + 2 ** (2 * N + 2)
    u, v, q, r = 1, 0, 0, 1
    for _ in range(N):
        if g & 1 and c >= 0:
            u, v, q, r = 2 * q, 2 * r, q - u, r - v
        else:
            u, v, q, r = 2 * u, 2 * v, q + (g & 1) * u, r + (g & 1) * v
        old = a
        _, a, b = step(c, a, b)
        c, f, g = step(c, f, g)
        t, s = t ^ old >> 1, s ^ (old | a) >> 1
    return c, f, g, s, t, a, b, (u, v, q, r)


def turn(a, b, c):
    return (b ^ c) & (b ^ a)


def run(N, passes, m, x):
    """The states after each pass of two groups, as integers: a, b, c, s, t, f before, f, g and the three matrices."""
    c, f, g, s, t = 0, m, x, 0, 0
    for _ in range(passes):
        f0 = f
        c, f, g, s, t, _, _, A = group(N, c, f, g, s, t)
        c, f, g, s, t, a, b, B = group(N, c, f, g, s, t)
        C = (B[0] * A[0] + B[1] * A[2], B[0] * A[1] + B[1] * A[3], B[2] * A[0] + B[3] * A[2], B[2] * A[1] + B[3] * A[3])
        yield a >> 1, b, c, s, t, f0, f, g, A, B, C


def limbs(x, n):
    low = [x >> 60 * i & 2**60 - 1 for i in range(n - 1)]
    top = x >> 60 * (n - 1)
    assert -2**63 <= top < 2**63
    return "".join(" %x" % (l % W ^ VEIL) for l in low + [top])


def trace(bits, m, x, invert):
    """The lines that test/symbol.c prints after each pass."""
    if x == 0:  # f stays long while limbs go; only the model in Lean has these lines
        yield from [None] * PASSES[bits]
        return
    n, turns, d, e = LIMBS[bits], 0, 0, 64
    div = lambda a: (a + -a * pow(m, -1, 2**60) % 2**60 * m) >> 60
    for i, (a, b, c, s, t, f0, f, g, A, B, C) in enumerate(run(30, PASSES[bits], m, x), 1):
        turns ^= turn(A[1], C[1], B[1]) ^ turn(f0 >> 60 * (n - 1), f >> 60 * (n - 1), C[1])
        if n > 2 and 129 * bits + 19 <= 56 * 60 * i + 73 * 60 * (n - 1):
            n -= 1
            assert max(abs(f), abs(g)) < 2 ** (60 * n)
        d, e = div(C[0] * d + C[1] * e), div(C[2] * d + C[3] * e)
        line = "pass %d" % i + "".join(" %x" % (w % W) for w in (a, b, c, s, t, turns))
        line += " f" + limbs(f, n) + " g" + limbs(g, n)
        yield line + (" d" + limbs(d, LIMBS[bits]) + " e" + limbs(e, LIMBS[bits]) if invert else "")
    assert abs(f) == 1


def mask(m, x):
    """All ones for the symbol 1. The sum starts with the term f_1 + f_2 of the modulus, which is even for p."""
    square = pow(x, m // 2, m) <= 1 if m in P.values() else jacobi(x, m) == 1
    return W - 1 if square == (m % 8 in (1, 7)) else 0


def expected(line):
    w = line.split()
    if w[0] == "step":
        a, g, c, s, t = ((int(x, 16) + 2**63) % W - 2**63 for x in w[1:])
        c, f, g = step(c, 2 * a + 1, g)
        yield "step" + "".join(" %x" % (x % W) for x in (f >> 1, g, c, s ^ (a | f >> 1), t ^ a))
        return
    bits, op, x, y = int(w[0]), w[1], int(w[2], 16), int(w[3], 16)
    m = int(w[4], 16) if len(w) > 4 else P[bits]
    xs = (x, y) if op == "2" else (x,)
    for lines in zip(*(trace(bits, m, z, op == "i") for z in xs)):
        yield from lines
    inv = [(x and pow(x, -1, m)) >> 64 * i & W - 1 for i in range(-(-bits // 64))] if op == "i" else []
    yield "out" + "".join(" %x" % z for z in [mask(m, z) for z in xs] + inv)


def slow():
    """Slow inputs, and note 000002's slow pairs of a modulus and an input."""
    xs = [int(l, 16) for l in open(f"{HERE}/slow.txt") if l[0] != "#"]
    text = open(f"{NOTE2}/proofs/NistP/Inversion/CountBelow.lean").read()
    pairs = [(int(f, 16), int(g, 16)) for f, g in re.findall(r"(0x[0-9a-f]{60,}),\s*(0x[0-9a-f]{60,})", text)]
    assert xs and pairs
    return xs, [(f, g) for f, g in pairs if f & 1 and 0 < g < f and gcd(f, g) == 1]


def cases(share=1):
    rnd = random.Random(16)
    edge = [0, 1, 2, 3, 2**30, 2**31 - 1, 2**62, 2**62 + 1, 2**62 + 2**31 - 1, 2**63 - 2, 2**63 - 1]
    edge = sorted({x % W for e in edge for x in (e, -e, ~e)})
    for a in edge:
        for g in edge:
            for c in (0, 1, 2, 2**62, 2**63 - 1, W - 1, W - 2, 2**63):
                yield "step %x %x %x %x %x" % (a, g, c, rnd.getrandbits(64), rnd.getrandbits(64))
    for _ in range(2000):
        yield "step %x %x %x %x %x" % tuple(rnd.getrandbits(64) for _ in range(5))
    xs, pairs = slow()
    for bits, p in P.items():
        near = [2**i + k for i in range(bits + 1) for k in (-1, 0, 1)]
        sparse = [sum(2 ** rnd.randrange(bits) for _ in range(rnd.randrange(2, 5))) for _ in range(200)]
        runs = [2**i - 2**j for i in range(30, bits, 30) for j in range(0, i, 30)]
        small = list(range(1, 65))
        every = near + sparse + runs + small
        every = [z % p for x in every for z in (x, -x)] + [rnd.randrange(p) for _ in range(600)]
        every = [x % p for x in xs if x % p] + sorted({x for x in every if x})[::share]
        for i, x in enumerate(every):
            yield "%d %s %x %x" % (bits, "12i"[i % 3], x, rnd.choice(every))
        for x in every[: len(xs)] + [0, 1, 2, p - 1, p - 2, p // 2, p // 2 + 1, 2**193 - 1]:  # the last ends with f d > p on P-521
            for op in "12i":
                yield "%d %s %x %x" % (bits, op, x, -x % p)
        yield from ("%d 2 0 %x" % (bits, 3), "%d 2 %x 0" % (bits, p - 1))
        for m, x in pairs + [(m, x) for m in (3, 5, 7, 9, 15, 17, 23) for x in range(1, m) if gcd(m, x) == 1]:
            if m < 2**bits:
                for op in "12i":
                    yield "%d %s %x %x %x" % (bits, op, x, m - x, m)


def small():
    """Groups of 2 to 5 steps, all odd m < 2^8 and all x prime to m, as many passes as the bound asks."""
    count = 0
    for N in range(2, 6):
        for m in range(3, 2**8, 2):
            passes = -(-(129 * m.bit_length() - 110) // (56 * 2 * N))
            for x in range(1, m):
                if gcd(m, x) == 1:
                    turns = False
                    for a, b, _, s, t, f0, f, _, A, B, C in run(N, passes, m, x):
                        assert (a + 2**N) >> N + 1 == B[1] and (b + 2 ** (N + 1)) >> N + 2 == B[3]
                        turns ^= turn(A[1], C[1], B[1]) ^ turn(f0, f, C[1]) < 0
                    odd = (s ^ t >> 1) & 1 ^ (s ^ t < 0) ^ turns
                    assert abs(f) == 1 and (0 if odd else W - 1) == mask(m, x), (N, m, x)
                    count += 1
    print("symbol, short groups:", count, "runs")


def check(program, share):
    lines = list(cases(share))
    got = subprocess.run(program, input="\n".join(lines) + "\n", capture_output=True, text=True, check=True)
    got = iter(got.stdout.splitlines())
    for line in lines:
        for want in expected(line):
            have = next(got, None)
            if have != want and (want or not have):
                sys.exit(f"{line}\nwant {want}\nhave {have}")
    assert next(got, None) is None
    print("symbol:", len(lines), "cases")


if __name__ == "__main__":
    share = int(os.environ.get("SHARE", 1))  # keep one in so many of the ordinary inputs
    if sys.argv[1] == "cases":
        print("\n".join(cases(share)))
    elif sys.argv[1] == "small":
        small()
    else:
        check(sys.argv[2], share)
