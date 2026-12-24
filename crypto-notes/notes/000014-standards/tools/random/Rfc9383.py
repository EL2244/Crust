#!/usr/bin/env python3
"""Rfc9383.py SEED COUNT: vectors on random inputs, with the groups and functions of Rfc9382.py."""
import random, sys
from Rfc9382 import flip, halves, prefixed, small, suites, x

def run(rng, S, refusals):
    G, string = S.G, lambda: rng.randbytes(rng.randrange(20))
    C, P, V, (w0, w1, a, b) = string(), string(), string(), (rng.randrange(G.p) for _ in range(4))
    outside = lambda Q: G.mul(G.p, Q) != G.I or G.mul(G.h, Q) == G.I
    unmask = lambda Q, M: G.add(Q, G.neg(G.mul(w0, M)))
    L, X, Y = G.mul(w1, G.P), G.add(G.mul(a, G.P), G.mul(w0, G.M)), G.add(G.mul(b, G.P), G.mul(w0, G.N))
    Z, W = G.mul(G.h * a, unmask(Y, G.N)), G.mul(G.h * w1, unmask(Y, G.N))
    rest = prefixed(P, V, G.M, G.N, X, Y, Z, W, S.number(w0))
    TT = prefixed(C) + rest
    K = S.hash(TT)
    KP, KV = halves(S.kdf(K, b"", b"ConfirmationKeys", 32 if S.cmac else 2 * S.L))
    shared, cP, cV = S.kdf(K, b"", b"SharedKey", S.L), S.mac(KP, Y), S.mac(KV, X)
    print(S.op("points"), "=>", x(G.M, G.N))
    print(S.op("TT"), x(C, P, V, X, Y, Z, W), w0, "=>", x(TT))
    print(S.op("TT"), x(None, P, V, X, Y, Z, W), w0, "=>", x(rest))
    print(S.op("ComputeTranscript"), x(C, P, V, X, Y, Z, W), w0, "=>", x(TT))
    print(S.op("keys"), x(TT, X, Y), "=>", x(K, KP, KV, cP, cV, shared))
    print(S.op("ComputeKeySchedule"), x(TT), "=>", x(KP, KV, shared))
    print(S.op("KDF"), x(C, TT, P), 99, "=>", x(S.kdf(TT, C, P, 99)))
    print(S.op("MAC"), x(KP, TT), "=>", x(S.mac(KP, TT)))
    least = ((G.p - 1).bit_length() + 64 + 7) // 8
    for n in least - 1, least, least + 3:
        s = prefixed(C, P, V)
        out = halves(bytes((s[i % len(s)] + i) % 256 for i in range(2 * n)))
        print(S.op("derive"), n, x(C, P, V), "=>", *([int.from_bytes(h, "big") % G.p for h in out] if n >= least else ["fail"]))
    prover, verifier = f"{S.op('Prover')} {x(C, P, V)} {w0} {w1} {a}", f"{S.op('Verifier')} {x(C, P, V)} {w0} {x(L)} {b}"
    print(prover, x(Y, cV), "=>", x(None, X) if outside(Y) else x(shared, X, cP))
    print(verifier, x(X, cP), "=>", x(None) if outside(X) else x(shared, Y, cV))
    print(S.op("not_in_subgroup"), x(G.I), "=> 1")
    if getattr(G, "edwards", 0):
        T = (G.G._curve.p - 1).to_bytes(G.size, "little")  # the point of order 2
        print(S.op("not_in_subgroup"), x(G.add(X, T)), "=> 1")
    if refusals:
        print(S.op("L"), w1, "=>", x(L))
        print(S.op("shares"), w0, w1, a, b, "=>", x(X, Y, Z, W, G.mul(G.h * b, unmask(X, G.M)), G.mul(G.h * b, L)))
        print(S.op("ProverInit"), w0, a, "=>", a, x(X))
        for Q in rng.choice(G.all), G.mul(G.p, rng.choice(G.all)), G.mul(G.h, rng.choice(G.all)):
            print(S.op("not_in_subgroup"), x(Q), "=>", int(outside(Q)))
            print(S.op("ProverFinish"), w0, w1, a, x(Q), "=>",
                  x(None) if outside(Q) else x(G.mul(G.h * a, unmask(Q, G.N)), G.mul(G.h * w1, unmask(Q, G.N))))
            print(S.op("VerifierFinish"), w0, x(L, Q), b, "=>",
                  x(None) if outside(Q) else x(Y, G.mul(G.h * b, unmask(Q, G.M)), G.mul(G.h * b, L)))
            if outside(Q):
                print(prover, x(Q, cV), "=> fail", x(X))
                print(verifier, x(Q, cP), "=> fail")
        print(prover, x(b"\5", cV), "=> fail", x(X))
        print(verifier, x(b"\5", cP), "=> fail")
        if not outside(X) and not outside(Y):
            print(prover, x(Y, flip(rng, cV)), "=> fail", x(X))
            print(verifier, x(X, flip(rng, cP)), "=> fail", x(Y, cV))
            print(prover, x(Y), "=> fail", x(X))
            print(verifier, x(X), "=> fail", x(Y, cV))

def limits(rng):
    print(small(rng, 64 + 32 + 17).op("points"), "=> fail")
    S = small(rng, 64 + 32 + 18)
    print(S.op("points"), "=>", x(S.G.M, S.G.N))
    S, z = small(rng, 200), bytes
    G = S.G
    for d in 0, 1:
        n = 199 - 80 - 18 - S.scalar + d
        for C, P, V in (z(n - 5), z(2), z(3)), (z(2), z(n - 5), z(3)), (z(2), z(3), z(n - 5)):
            TT = x(prefixed(C, P, V, G.M, G.N, G.P, G.M, G.N, G.P, S.number(1)))
            for op in "TT", "ComputeTranscript":
                print(S.op(op), x(C, P, V, G.P, G.M, G.N, G.P), 1, "=>", "fail" if d else TT)
        K = S.hash(z(199))
        keys = *halves(S.kdf(K, b"", b"ConfirmationKeys", 64)), S.kdf(K, b"", b"SharedKey", 32)
        print(S.op("ComputeKeySchedule"), x(z(199 + d)), "=>", "fail" if d else x(*keys))
        print(S.op("keys"), x(z(199 + d), G.M, G.N), "=>",
              "fail" if d else x(K, *keys[:2], S.mac(keys[0], G.N), S.mac(keys[1], G.M), keys[2]))
        print(S.op("MAC"), x(z(32), z(135 + d)), "=>", "fail" if d else x(S.mac(z(32), z(135))))
        print(S.op("KDF"), x(z(199 + d), z(9), z(9)), 9, "=>", "fail" if d else x(S.kdf(z(9), z(199), z(9), 9)))

rng = random.Random(int(sys.argv[1]))
for S in suites():
    run(rng, S, False)
limits(rng)
S = small(rng, 2 ** 61, True)  # the cofactor annihilates the subgroup
print(S.op("not_in_subgroup"), x(S.G.P), "=> 1")
for _ in range(int(sys.argv[2])):
    run(rng, small(rng, 2 ** 61), True)
    p, k = rng.randrange(1, 999), rng.randrange(99)
    print("minimumLength", p, k, "=>", 2 * ((p - 1).bit_length() + k))
