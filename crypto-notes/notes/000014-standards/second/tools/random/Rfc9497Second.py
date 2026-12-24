#!/usr/bin/env python3
"""Rfc9497Second.py SEED COUNT: runs of the protocols with their errors, from oprf_second.py."""
import math, random, sys
from fractions import Fraction
from oprf_second import *
rng, count = random.Random(int(sys.argv[1])), int(sys.argv[2])  # the Mersenne Twister
x = lambda s: "x" + s.hex()
fail = lambda name: ["fail", ERRORS.index(name)]

def line(op, G, *args, out):
    try:
        out = out() if callable(out) else out
    except Error as e:
        out = fail(e.args[0])
    print(f"{op}-{G.name}", *args, "=>", *out)

def runs(G):
    k, e = lambda s: x(G.scalar(s)), lambda P: x(G.element(P))
    some = lambda: rng.randrange(1, G.n)
    text = lambda: rng.randbytes(rng.choice([0, 1, 20]))
    keys = lambda s: [k(s), e(G.mul(s, G.g))]
    mode, sk, r, info, m = rng.randrange(3), some(), some(), text(), rng.choice([1, 1, 2, 3])
    if rng.random() < 0.3 and G.tweak(info):
        sk = -G.tweak(info) % G.n
    pk = G.mul(sk, G.g)
    for size, op in ((32, "derive"), (rng.choice([1, 48, 255]), "deriveFrom")):
        seed = bytes([rng.choice([0, 200, 254, 255])]) + rng.randbytes(size - 1)
        line(op, G, mode, x(seed), x(info), out=lambda: keys(G.derive(mode, seed, info)))
    line("generate", G, k(sk), out=keys(sk))
    a, b = text(), some()
    line("blind", G, mode, x(a), k(b), out=lambda: [e(G.mul(b, G.input(mode, a)))])
    line("evaluate", G, mode, k(sk), x(a), out=lambda: [x(G.output(a, None, G.mul(sk, G.input(mode, a))))])
    def evaluate():
        P = G.input(2, a)
        return [x(G.output(a, info, G.mul(pow(G.tweaked(sk, info), -1, G.n), P)))]
    line("POPRF.evaluate", G, k(sk), x(a), x(info), out=evaluate)
    def blind():
        key = G.add(G.mul(G.tweak(info), G.g), pk)
        if G.zero(key): raise Error("invalidInput")
        return [e(G.mul(b, G.input(2, a))), e(key)]
    line("POPRF.blind", G, x(a), x(info), e(pk), k(b), out=blind)
    rows = [(text(), some(), G.mul(some(), G.g)) for _ in range(m)]
    B = [row[2] for row in rows]
    wrong = lambda l: l if rng.random() < 0.7 else l[:-1] + [G.mul(some(), G.g)]
    D = wrong([G.mul(sk, P) for P in B])
    M, Z = G.composites(mode, pk, B, D)
    holds = all(G.element(G.mul(sk, c)) == G.element(d) for c, d in zip(B, D))
    A = G.g if rng.random() < 0.7 else G.mul(2, G.g)
    line("composites", G, mode, k(sk), e(A), e(pk), *(e(P) for c in zip(B, D) for P in c),
         out=[e(M), e(Z), e(M), e(G.mul(sk, M)), f"b{int(holds and A == G.g)}"])
    proof = lambda c, s: x(G.scalar(c) + G.scalar(s))
    pending = lambda E: [s for (a, b, P), Q in zip(rows, E) for s in (x(a), k(b), e(P), e(Q))]
    outputs = lambda E, info: [x(G.output(a, info, G.mul(pow(b, -1, G.n), Q))) for (a, b, _), Q in zip(rows, E)]
    E = [G.mul(sk, P) for P in B]
    line("OPRF.blindEvaluate", G, k(sk), e(B[0]), out=[e(E[0])])
    line("OPRF.finalize", G, *pending(E)[:4], out=outputs(E, None)[:1])
    line("VOPRF.blindEvaluate", G, k(sk), e(pk), k(r), *map(e, B), out=[*map(e, E), proof(*G.prove(1, sk, pk, B, E, r))])
    def respond():
        t = G.tweaked(sk, info)
        E = [G.mul(pow(t, -1, G.n), P) for P in B]
        return [*map(e, E), proof(*G.prove(2, t, G.mul(t, G.g), E, B, r))]
    line("POPRF.blindEvaluate", G, k(sk), x(info), k(r), *map(e, B), out=respond)
    # A proof from r = 0 makes t2 and t3 the identity.
    for r, change in ((r, 0), (0, 0), (r, 1)):
        E = wrong([G.mul(sk, P) for P in B])
        c, s = G.prove(1, sk, pk, B, E, r)
        s = (s + change) % G.n
        line("VOPRF.finalize", G, e(pk), proof(c, s), *pending(E),
             out=lambda: G.verify(1, pk, B, E, c, s) or outputs(E, None))
        E = wrong([G.mul(pow(sk, -1, G.n), P) for P in B])
        c, s = G.prove(2, sk, pk, E, B, r)
        c = (c + change) % G.n
        line("POPRF.finalize", G, e(pk), x(info), proof(c, s), *pending(E),
             out=lambda: G.verify(2, pk, E, B, c, s) or outputs(E, info))

def formats(G):
    n, Ns, bits = G.n, G.Ns, (G.n - 1).bit_length()
    L = math.ceil(Fraction(3 * bits, 2) / 8)
    line("sizes", G, out=[n, G.Ne, Ns, G.Nh, L, math.ceil(Fraction(3 * bits // 2, 8))])
    for mode in range(3):
        line("context", G, mode, out=[x(G.tag(b"", mode))])
    values = [0, 1, n - 1, n, 256**Ns - 1, rng.randrange(n)]
    for s in values:
        line("scalar", G, x(G.scalar(s)), out=[s, x(G.scalar(s))] if s < n else fail("deserialize"))
        t = rng.choice(values)
        line("proof", G, x(G.scalar(s) + G.scalar(t)), out=[s, t] if max(s, t) < n else fail("deserialize"))
    for size in (0, Ns - 1, Ns + 1):
        line("scalar", G, x(bytes(size)), out=fail("deserialize"))
    for size in (0, Ns - 1, Ns, 2 * Ns - 1, 2 * Ns + 1):
        line("proof", G, x(bytes(size)), out=fail("deserialize"))
    for size in (0, 1, G.Ne - 1, G.Ne, G.Ne + 1):
        line("element", G, x(bytes(size)), out=fail("inputValidation"))
    line("element", G, x(b"\xff" * G.Ne), out=fail("inputValidation"))
    for low in (0, 1):
        draws = [rng.choice(values + [None]) for _ in range(rng.randrange(5))]
        s = next((s for s in draws if s is None or low <= s < n), None)
        line("rejection", G, low, *("fail" if s is None else x(G.scalar(s)) for s in draws), out=["fail" if s is None else s])
        for s in (bytes(L), rng.randbytes(L), (n - 1).to_bytes(L, "big"), n.to_bytes(L, "big")):
            line("extra", G, low, x(s), out=[int.from_bytes(s, o) % (n - low) + low for o in ("big", "little")])
        line("extra", G, low, "fail", out=["fail", "fail"])
    for b in (bits - 1, bits, bits + 1):
        for s in (0, rng.getrandbits(b), 2**b - 1):
            line("near", G, b, s, out=[s % n if (n - 2**b)**2 < 2**b else "fail"])

for G in (R255, D448, P256, P384, P521, toy):
    formats(G)
for G in (P256, P384, P521):
    P = G.mul(rng.randrange(1, G.n), G.g)
    s = G.element(P)
    line("element", G, x(s), out=[x(s)])
    off = next(v for v in range(99) if pow(v**3 - 3 * v + G.b, (G.p - 1) // 2, G.p) != 1)
    for bad in (b"\4" + s[1:], b"\0" + s[1:], b"\4" + s[1:] + int(P.y).to_bytes(G.Ns, "big"),
                b"\2" + G.p.to_bytes(G.Ns, "big"), b"\2" + off.to_bytes(G.Ns, "big")):
        line("element", G, x(bad), out=fail("inputValidation"))
    for _ in range(max(1, count // 10)):
        runs(G)
for G in (R255, D448):
    info, seed = rng.randbytes(9), rng.randbytes(32)
    line("secret", G, x(seed), x(info), out=[x(G.scalar(G.derive(0, seed, info)))])
    line("POPRF.evaluate", G, x(G.scalar(-G.tweak(info) % G.n)), "x00", x(info), out=fail("inverse"))
for _ in range(10 * count):
    runs(toy)
for n in (0, 1, 255, 256, 65534, 65535):
    print(f"framed {n} =>", x((two(n) + b"\7" * n)[:3]), n + 2, f"b{int(n < 65535)}")
for b in range(2, 40):
    print(f"lengths {2**b - 1} =>", -(-3 * b // 16), -(-(3 * b // 2) // 8))
