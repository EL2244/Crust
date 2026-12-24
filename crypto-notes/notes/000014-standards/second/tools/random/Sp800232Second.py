#!/usr/bin/env python3
"""Sp800232Second.py SEED COUNT: vectors on random inputs from Python's strings and integers. The S-box is computed
on whole words by a circuit, and the constants by a formula."""
import random, sys
rng = random.Random(int(sys.argv[1]))
line = lambda op, args, *out: print("second." + op, *args, "=>", *out)
bits = lambda n: "".join(rng.choice("01") for _ in range(n))
lsb = lambda x, n: format(x, f"0{n}b")[::-1]
show = lambda S: "x" + b"".join(w.to_bytes(8, "little") for w in S).hex()
ONES = 2 ** 64 - 1

def p_S(S):
    x0, x1, x2, x3, x4 = S
    x0 ^= x4; x4 ^= x3; x2 ^= x1
    x = [x0, x1, x2, x3, x4]
    x0, x1, x2, x3, x4 = (x[i] ^ (x[(i + 1) % 5] ^ ONES) & x[(i + 2) % 5] for i in range(5))
    x1 ^= x0; x0 ^= x4; x3 ^= x2
    return [x0, x1, x2 ^ ONES, x3, x4]

def p_L(S):
    ror = lambda w, i: (w >> i | w << 64 - i) & ONES
    return [w ^ ror(w, a) ^ ror(w, b) for w, (a, b) in zip(S, ((19, 28), (61, 39), (1, 6), (10, 17), (7, 41)))]

def ascon_p(rnd, S):
    for i in range(16 - rnd, 16):
        S = p_L(p_S(S[:2] + [S[2] ^ (3 - i) % 16 * 16 ^ (12 + i) % 16] + S[3:]))
    return S

for rnd in range(18):
    S = [rng.getrandbits(64) for _ in range(5)]
    line("Ascon-p", [rnd, show(S)], show(ascon_p(rnd, S)) if 1 <= rnd <= 16 else "fail")
for _ in range(int(sys.argv[2])):
    S = [rng.getrandbits(64) for _ in range(5)]
    line("p_S", [show(S)], show(p_S(S)))
    line("p_L", [show(S)], show(p_L(S)))
    r = rng.randrange(1, 9); X = bits(rng.randrange(30))
    line("parse", ["b" + X, r], *("b" + X[i:i + r] for i in range(0, len(X) + 1, r)))
    line("pad", ["b" + X, r], "b" + X + "1" + "0" * ((-len(X) - 1) % r))
    i, j = rng.randrange(32), rng.randrange(-1, 32)
    line("sub", ["b" + X, i, j], "b" + X[i:j + 1] if j < len(X) else "fail")
    i = rng.randrange(300); Y = bits(rng.randrange(20)); old = "".join(lsb(w, 64) for w in S)
    new = old[:i] + Y + old[i + len(Y):]
    line("assign", [show(S), i, i + len(Y) - 1, "b" + Y], "x" + int(new[::-1], 2).to_bytes(40, "little").hex())
    line("int64", [S[0]], "b" + lsb(S[0], 64))
    f = [rng.getrandbits(n) for n in (8, 4, 4, 16, 8)]
    line("IV", f, "b" + lsb(f[0] | f[1] << 16 | f[2] << 20 | f[3] << 24 | f[4] << 40, 64))
