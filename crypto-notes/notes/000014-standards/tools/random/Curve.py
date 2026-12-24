#!/usr/bin/env python3
"""Curve.py SEED COUNT: vectors for Standards.Curve. Each curve is mapped to y^2 = x^3 + a2 x^2 + a4 x + a6,
where PARI adds points if cypari is installed, and otherwise the function add below."""
import random, sys
try:
    from cypari import pari
except ImportError:
    pari = None

def add(p, E, P, Q):
    if pari:
        R = pari(f"lift(elladd(ellinit([0,{E[0]},0,{E[1]},{E[2]}],{p}),{list(P or [0])},{list(Q or [0])}))")
        return (int(R[0]), int(R[1])) if len(R) == 2 else None
    if P is None or Q is None:
        return P or Q
    (x, y), (s, t) = P, Q
    if x == s and (y + t) % p == 0:
        return None
    m = (t - y) * pow(s - x, -1, p) if x != s else (3 * x * x + 2 * E[0] * x + E[1]) * pow(2 * y, -1, p)
    z = (m * m - E[0] - x - s) % p
    return z, (m * (x - z) - y) % p

def mul(p, E, k, P):
    R = None
    for bit in bin(k)[2:]:
        R = add(p, E, R, R)
        R = add(p, E, R, P) if bit == "1" else R
    return R

square = lambda p, a: pow(a, (p - 1) // 2, p) != p - 1
root = lambda p, a: pow(a, (p + 1) // 4, p)  # p = 3 mod 4
show = lambda *Ps: " ".join("fail" if P is None else " ".join(map(str, P)) for P in Ps)

def point(rng, p, f):
    x = rng.randrange(p)
    return (x, rng.choice([1, -1]) * root(p, f(x) % p) % p) if square(p, f(x) % p) else point(rng, p, f)

def main(rng, p):
    a, b, k = rng.randrange(1, p), rng.randrange(1, p), rng.randrange(1, p)
    inv = lambda v: pow(v, -1, p)
    neg = lambda P: (P[0], -P[1] % p)
    if (4 * a**3 + 27 * b * b) % p:
        P, Q = (point(rng, p, lambda x: x**3 + a * x + b) for _ in range(2))
        E = (0, a, b)
        print(f"weierstrass {p} {a} {b} {show(P, Q)} {k} =>",
              show(add(p, E, P, Q), add(p, E, P, P), None, P, Q, neg(P), None, mul(p, E, k, P)))
        print(f"on-curve {p} {a} {b} {show(P)} => b1", *(f"b{int(c % p == 0)}" for x, y in [P] for c in
              (b * y * y - x**3 - a * x * x - x, a * x * x + y * y - 1 - b * x * x * y * y)))
    if (a * a - 4) % p:
        P, Q = (point(rng, p, lambda u: (u**3 + a * u * u + u) * inv(b)) for _ in range(2))
        E, to = (a * b % p, b * b % p, 0), lambda P: (b * P[0] % p, b * b * P[1] % p)
        back = lambda P: P and (P[0] * inv(b) % p, P[1] * inv(b * b) % p)
        print(f"montgomery {p} {a} {b} {show(P, Q)} {k} =>", show(back(add(p, E, to(P), to(Q))),
              back(add(p, E, to(P), to(P))), None, P, Q, neg(P), None, back(mul(p, E, k, to(P)))))
        print(f"on-curve {p} {a} {b} {show(P)} => b{int((P[1]**2 - P[0]**3 - a * P[0] - b) % p == 0)} b1",
              f"b{int((a * P[0]**2 + P[1]**2 - 1 - b * P[0]**2 * P[1]**2) % p == 0)}")
    if square(p, a) and not square(p, b):
        P, Q = (point(rng, p, lambda x: (1 - a * x * x) * inv(1 - b * x * x)) for _ in range(2))
        A, B = 2 * (a + b) * inv(a - b), 4 * inv(a - b)
        E = (A * B % p, B * B % p, 0)
        def to(P):
            x, y = P
            return (None if y == 1 else (0, 0)) if x == 0 else \
                (B * (1 + y) * inv(1 - y) % p, B * B * (1 + y) * inv((1 - y) * x) % p)
        def back(P):
            if P is None or P == (0, 0):
                return (0, p - 1 if P else 1)
            return B * P[0] * inv(P[1]) % p, (P[0] - B) * inv(P[0] + B) % p
        ext = lambda P: (*P, P[0] * P[1] % p)
        S = back(add(p, E, to(P), to(Q)))
        print(f"edwards {p} {a} {b} {show(P, Q)} {k} =>",
              show(S, back(add(p, E, to(P), to(P))), (-P[0] % p, P[1]), back(mul(p, E, k, to(P)))))
        print(f"extended {p} {a} {b} {show(P, Q)} {k} =>", show(*map(ext, (S, back(add(p, E, to(Q), to(Q))),
              (-Q[0] % p, Q[1]), back(mul(p, E, k, to(Q)))))))
        print(f"on-curve {p} {a} {b} {show(P)} => b{int((P[1]**2 - P[0]**3 - a * P[0] - b) % p == 0)}",
              f"b{int((b * P[1]**2 - P[0]**3 - a * P[0]**2 - P[0]) % p == 0)} b1")

if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]))
    for _ in range(int(sys.argv[2])):
        for p in (7, 11, 19, 251, 2**127 - 1):
            main(rng, p)
