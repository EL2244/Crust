#!/usr/bin/env python3
"""Rfc9383Second.py SEED COUNT: vectors on random inputs, with the groups and functions of spake_second.py."""
import random, sys
from spake_second import *
rng = random.Random(int(sys.argv[1]))
some = lambda lo, hi: rng.randbytes(rng.randint(lo, hi))

for i in range(int(sys.argv[2])):
    g, f, m = GROUPS[(0, 3, 4, 0, 3, 4, 1, 3, 4, 2)[i % 10]], rng.choice(list(HASHES)), rng.choice(["HMAC", "CMAC"])
    context, P, V = rng.choice([None, b"", some(1, 60)]), some(0, 20), some(0, 300)
    w0, w1, a, b = (rng.choice([1, g.p - 1, rng.getrandbits(200)] + [rng.randrange(g.p)] * 8) for _ in range(4))
    M, N, given = g.M, g.N, "-1 -1"
    if rng.random() < .3:
        M, N = g.P * rng.randrange(g.p), rng.choice([g.I, g.P * rng.randrange(g.p)])
        given = f"{x(g.encode(M))} {x(g.encode(N))}"
    L, X, Y = g.P * w1, g.P * a + M * w0, g.P * b + N * w0
    Z, W = g.P * (g.h * a * b % g.p), g.P * (g.h * w1 * b % g.p)
    TT = framed(*[context][:context is not None], P, V, *map(g.encode, (M, N, X, Y, Z, W)), w0.to_bytes(g.width))
    K = digest(f, TT)
    k = len(K) if m == "HMAC" else 16
    Kc, shared = kdf(f, K, b"ConfirmationKeys", 2 * k), kdf(f, K, b"SharedKey", len(K))
    cP, cV = mac(f, m, Kc[:k], g.encode(Y)), mac(f, m, Kc[k:], g.encode(X))
    head = f"{g.name}-{f}-{m} {given} {-1 if context is None else x(context)} {x(P)} {x(V)} {w0}"
    print(f"values-{head} {w1} {a} {b} =>", *map(x, (*map(g.encode, (L, X, Y, Z, W, Z, W)), TT, K, Kc[:k], Kc[k:], cP, cV, shared)))
    prover, verifier = f"prover-{head} {w1} {a}", f"verifier-{head} {x(g.encode(L))} {b}"
    X_, Y_, cP, cV, shared = map(x, (g.encode(X), g.encode(Y), cP, cV, shared))
    print(f"{prover} => {X_} 0\n{prover} {Y_} => {X_} 0\n{prover} {Y_} {cP} => {X_} fail 2\n{prover} {Y_} {cV} => {X_} {cP} {shared}")
    print(f"{verifier} => 0\n{verifier} {X_} => {Y_} {cV} 0\n{verifier} {X_} {cV} => {Y_} {cV} fail 2")
    print(f"{verifier} {X_} {cP} => {Y_} {cV} {shared}")
    outside = [g.I] + ([g.small(rng), X + g.small(rng)] if g.edwards else [])
    for s in [*map(g.encode, outside), *malformed(g, g.P * rng.randrange(1, g.p))]:
        print(f"accept-{g.name} {x(s)} => fail\n{verifier} {x(s)} => fail 1")
    print(f"{prover} {x(g.encode(outside[-1]))} => {X_} fail 1\naccept-{g.name} {X_} => {X_}")

    least = 2 * ((g.p - 1).bit_length() + 64)
    print(f"least-{g.name} {64 + i} =>", least + 2 * i)
    pw = some(0, 30)
    register = lambda s: f"register-{g.name} {x(pw)} {x(P)} {x(V)} {x(framed(pw, P, V))} {x(s)} =>"
    print(register(bytes(-(-least // 8) - 1)), "fail")
    for n in -(-least // 8), -(-least // 8) + 1, rng.randint(200, 300):
        bits = f"{int.from_bytes(s := rng.randbytes(n)):0{8 * n}b}"
        print(register(s), int(bits[:4 * n], 2) % g.p, int(bits[4 * n:], 2) % g.p)
