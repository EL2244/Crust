#!/usr/bin/env python3
"""Rfc9382Second.py SEED COUNT: vectors on random inputs, with the groups and functions of spake_second.py."""
import random, sys
from spake_second import *
rng = random.Random(int(sys.argv[1]))
some = lambda lo, hi: rng.randbytes(rng.randint(lo, hi))

for i in range(int(sys.argv[2])):
    g, f, m = GROUPS[(0, 3, 4, 0, 3, 4, 1, 3, 4, 2)[i % 10]], rng.choice(list(HASHES)), rng.choice(["HMAC", "CMAC"])
    A, B, aad = some(0, 20), some(0, 300), rng.choice([b"", some(1, 40), rng.randbytes(8176)])
    w, a, b = (rng.choice([0, 1, g.p - 1, rng.getrandbits(200)] + [rng.randrange(g.p)] * 8) for _ in range(3))
    M, N, given = g.M, g.N, "-1 -1"
    if rng.random() < .3:
        M = g.P * rng.randrange(g.p)
        N = rng.choice([M, g.P * rng.randrange(g.p)])
        given = f"{x(g.encode(M))} {x(g.encode(N))}"
    pA, pB = M * w + g.P * a, N * w + g.P * b

    def derive(pA, pB, K):
        TT = framed(A, B, g.encode(pA), g.encode(pB), g.encode(K), w.to_bytes(g.width))
        d = digest(f, TT)
        Ke, Ka = d[:len(d) // 2], d[len(d) // 2:]
        k = len(Ka) if m == "HMAC" else 16
        Kc = kdf(f, Ka, b"ConfirmationKeys" + aad, 2 * k)
        return TT, Ke, Ka, Ke, Kc[:k], Kc[k:], mac(f, m, Kc[:k], TT), mac(f, m, Kc[k:], TT)

    head = f"{g.name}-{f}-{m} {given} {x(A)} {x(B)} {x(aad)} {w}"
    K = g.P * (g.h * a * b % g.p)
    out = derive(pA, pB, K)
    Ke, cA, cB, pA_, pB_ = map(x, (out[1], *out[-2:], g.encode(pA), g.encode(pB)))
    print(f"values-{head} {a} {b} =>", pA_, pB_, x(g.encode(K)), x(g.encode(K)), *map(x, out))
    print(f"party-{head} 0 {a} => {pA_} 0")
    print(f"party-{head} 1 {b} => 0")
    print(f"party-{head} 0 {a} {pB_} {cA} => {pA_} {cA} fail 2")
    print(f"party-{head} 1 {b} {pA_} => {pB_} 0")
    print(f"party-{head} 1 {b} {pA_} {cA[:-2]} => {pB_} fail 2")
    print(f"party-{head} 1 {b} {pA_} {cA} x => {pB_} {cB} {Ke}")
    # A share outside the subgroup, or the unit, is an element of the group.
    R = rng.choice([pB + g.small(rng), g.small(rng)]) if g.edwards else g.I
    out = derive(pA, R, (R + -(N * w)) * (g.h * a))
    print(f"party-{head} 0 {a} {x(g.encode(R))} {x(out[-1])} => {pA_} {x(out[-2])} {x(out[1])}")
    for s in malformed(g, g.P * rng.randrange(1, g.p)):
        print(f"party-{head} 1 {b} {x(s)} => fail 1\nrecode-{g.name} {x(s)} => fail")
    print(f"party-{head} 0 {a} x => {pA_} fail 1")

    s, n = some(0, 100), rng.randrange(20)
    print(f"w-{g.name} {x(s)} =>", int.from_bytes(s) % g.p, x((int.from_bytes(s) % g.p).to_bytes(g.width)))
    print(f"candidate-{g.name} {x(s)} {n} =>", x(g.candidate(s, n)))
    print(f"suitable-{g.name} {x(g.candidate(s, n))} => b{int(g.suitable(g.candidate(s, n)))}")
    print(f"element-{g.name} {i % 2} =>", x(g.encode((g.M, g.N)[i % 2])))
    if g.edwards:
        print(f"suitable-{g.name} {x(g.encode(g.I))} => b0\nsuitable-{g.name} {x(g.encode(g.P + g.small(rng)))} => b0")
    if g.name != "P521":
        print(f"generate-{g.name} {x(s)} =>", x(g.generate(s)))
    print(f"framed {x(A)} {x(aad)} {x(B)} =>", x(framed(A, aad, B)))
    for r, letter in enumerate((b"M", b"N")):
        print(f"per-user-{f} {r} {x(A)} {x(B)} =>", x(digest(f, letter + b" SPAKE2" + framed(A, B))))
        print(f"symmetric-{f} {r} =>", x(digest(f, b"M AND N SPAKE2")))
        print(f"other-curve {r} {x(s)} =>", x(letter + b" SPAKE2 seed OID " + s))
    most = 255 * HASHES[f].digest_size
    print(f"HKDF-{f} {x(A)} {x(B)} {x(s)} {n + 1} =>", x(kdf(f, A, s, n + 1, B)))
    print(f"HKDF-{f} {x(A)} {x(B)} {x(s)} {most + 1} => fail")
