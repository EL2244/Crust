#!/usr/bin/env python3
"""Sp800232.py SEED COUNT: vectors on random inputs of any bit length, from the functions written on Python's
integers as Appendix A.2 describes, with the S-box as our circuit on words (Lemmas.lean). Bit i of a string is
bit i of its integer."""
import random, sys
rng = random.Random(int(sys.argv[1]))
x = lambda v, n: "x" + v.to_bytes((n + 7) // 8, "little").hex()
s = lambda v, n: f"{x(v, n)} {n}"
b = lambda v, n: "b" + (format(v, f"0{n}b")[::-1] if n else "")
low = lambda v, n: v & (1 << n) - 1
show = lambda op, args, out: print(op, *args, "=>", *out)

const = lambda i: (3 - i) % 16 * 16 + (12 + i) % 16
pC = lambda c, w: w[:2] + [w[2] ^ c] + w[3:]
def pS(w):
    x0, x1, x2, x3, x4 = w
    x0, x4, x2 = x0 ^ x4, x4 ^ x3, x2 ^ x1
    x0, x1, x2, x3, x4 = x0 ^ ~x1 & x2, x1 ^ ~x2 & x3, x2 ^ ~x3 & x4, x3 ^ ~x4 & x0, x4 ^ ~x0 & x1
    return [x0 ^ x4, x1 ^ x0, low(~x2, 64), x3 ^ x2, x4]
pL = lambda w: [low(v ^ (v | v << 64) >> i ^ (v | v << 64) >> j, 64)
                for v, (i, j) in zip(w, [(19, 28), (61, 39), (1, 6), (10, 17), (7, 41)])]
def p(rnd, S):
    w = [low(S >> 64 * i, 64) for i in range(5)]
    for i in range(16 - rnd, 16):
        w = pL(pS(pC(const(i), w)))
    return sum(v << 64 * i for i, v in enumerate(w))
blocks = lambda v, n, r: [low((v | 1 << n) >> i, r) for i in range(0, n + 1, r)]

def enc(K, N, A, a, P, n):
    S, C = p(12, 0x00001000808c0001 | K << 64 | N << 192) ^ K << 192, 0
    for block in blocks(A, a, 128) if a else []:
        S = p(8, S ^ block)
    S ^= 1 << 319
    for i, block in enumerate(blocks(P, n, 128)):
        S = (p(8, S) if i else S) ^ block
        C |= low(S, 128) << 128 * i
    return low(C, n), p(12, S ^ K << 128) >> 192 ^ K

def sponge(IV, absorbed, L):
    S, H = p(12, IV), 0
    for block in absorbed:
        S = p(12, S ^ block)
    for i in range(0, L, 64):
        S, H = p(12, S), H | low(S, 64) << i
    return low(H, L)

length = lambda r: rng.choice([0, 1, r - 1, r, r + 1, 2 * r - 1, 2 * r, rng.randrange(4 * r)])
for count in range(int(sys.argv[2])):
    n, r = rng.randrange(30), rng.randrange(1, 12)
    X, i, j = rng.getrandbits(n), rng.randrange(n + 2), rng.randrange(-1, n)
    k = max(j + 1 - i, 0)
    Y = rng.getrandbits(k)
    show("ascon-slice", [b(X, n), i, j], [b(low(X >> i, k), k)])
    show("ascon-assign", [b(X, n), i, j, b(Y, k)], [b(X ^ (low(X >> i, k) ^ Y) << i, n)])
    show("ascon-slice", [b(X, n), i, n], ["fail"])
    show("ascon-assign", [b(X, n), n, n, "b1"], ["fail"])
    show("ascon-assign", [b(X, n), i, j, b(Y, k + 1)], ["fail"])
    show("ascon-parse", [b(X, n), r], [b(low(X >> i, r), min(r, n - i)) for i in range(0, n + 1, r)])
    show("ascon-pad", [b(X, n), r], [b(X | 1 << n, (n // r + 1) * r)])
    w, c, rnd = [rng.getrandbits(64) for _ in range(5)], rng.getrandbits(64), 16 - count % 16
    show("int64", [c], [b(c, 64)])
    for op, args, out in ("pC", [c], pC(c, w)), ("pS", [], pS(w)), ("pL", [], pL(w)), ("p", [c], pL(pS(pC(c, w)))):
        show("ascon-" + op, args + w, out)
    S = p(rnd, sum(v << 64 * i for i, v in enumerate(w)))
    show("Ascon-p", [rnd] + w, [low(S >> 64 * i, 64) for i in range(5)])
    fields = [rng.getrandbits(n) for n in (8, 4, 4, 16, 8)]
    show("ascon-initialValue", fields, [sum(f << i for f, i in zip(fields, (0, 16, 20, 24, 40)))])

    K, mask, N, a, n, t = *(rng.getrandbits(128) for _ in range(3)), length(128), length(128), rng.randrange(32, 129)
    A, P = rng.getrandbits(a), rng.getrandbits(n)
    C, T = enc(K, N, A, a, P, n)
    for e, d, key, nonce in ("Ascon-AEAD128.enc", "Ascon-AEAD128.dec", x(K, 128), N), \
                            ("ascon-E", "ascon-D", x(K | mask << 128, 256), N ^ mask):
        head = [key, x(nonce, 128), s(A, a)]
        show(e, head + [s(P, n), t], [x(C, n), x(low(T, t), t)])
        show(d, head + [s(C, n), s(low(T, t), t)], [x(P, n)])
        for wrong in 0, t - 1, rng.randrange(t):
            show(d, head + [s(C, n), s(low(T, t) ^ 1 << wrong, t)], ["fail"])
    head = [x(K, 128), x(N, 128), s(A, a)]
    show("ascon-steps-enc", head + [s(P, n), 128], [x(C, n), x(T, 128)])
    show("ascon-steps-dec", head + [s(C, n), s(T, 128)], [x(P, n)])
    show("ascon-steps-dec", head + [s(C, n), s(T ^ 1 << rng.randrange(128), 128)], ["fail"])
    n, L, z = length(64), length(64) + 1, rng.choice([length(64), 2047, 2048])
    M, Z = rng.getrandbits(n), rng.getrandbits(z)
    for name in "Ascon-", "ascon-steps-":
        show(name + "Hash256", [s(M, n)], [x(sponge(0x0000080100cc0002, blocks(M, n, 64), 256), 256)])
        show(name + "XOF128", [s(M, n), L], [x(sponge(0x0000080000cc0003, blocks(M, n, 64), L), L)])
        show(name + "CXOF128", [s(M, n), L, s(Z, z)],
             [x(sponge(0x0000080000cc0004, [z] + blocks(Z, z, 64) + blocks(M, n, 64), L), L)])
    i, Ls = rng.randrange(n + 1), [length(64) + 1 for _ in range(3)]
    H = sponge(0x0000080000cc0003, blocks(M, n, 64), sum(Ls))
    show("ascon-stream", [b(low(M, i), i), b(M >> i, n - i)] + Ls,
         [b(low(H >> sum(Ls[:j]), L), L) for j, L in enumerate(Ls)])
