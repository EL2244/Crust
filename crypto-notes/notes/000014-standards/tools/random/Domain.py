#!/usr/bin/env python3
"""Domain.py SEED COUNT: vectors for Standards.Domain, from PARI if cypari is installed, and otherwise from the
functions below. A field is (p,) or (m, r), a curve is (field, a, b), and None is the point at infinity."""
import random, sys
import BinaryField as B
from BinaryField import pari

size = lambda K: K[0] if len(K) == 1 else 2 ** K[0]
name = lambda K: str(K[0]) if len(K) == 1 else f"b {K[0]} {K[1]}"
show = lambda *Ps: " ".join("fail" if P is None else f"{P[0]} {P[1]}" for P in Ps)

def on(E, P):
    K, a, b = E
    if P is None:
        return True
    x, y = P
    if len(K) == 1:
        return (y * y - x**3 - a * x - b) % K[0] == 0
    xx = B.mul(*K, x, x)
    return B.mul(*K, y, x ^ y) == B.mul(*K, xx, x ^ a) ^ b

neg = lambda E, P: P and (P[0], -P[1] % E[0][0] if len(E[0]) == 1 else P[0] ^ P[1])

def in_pari(E, expression, *points):
    K, a, b = E
    if len(K) == 1:
        e, curve, back = str, f"ellinit([{a},{b}],{K[0]})", "lift"
    else:
        pari(f"g=ffgen({B.poly(2**K[0] + K[1])},'t)")
        e = lambda v: f"subst(Pol(binary({v}),'s),'s,g)*g^0"
        curve, back = f"ellinit([1,{e(a)},0,0,{e(b)}],g)", "(v->subst(v.pol,'t,2))"
    R = pari(f"R={expression}".format(curve, *(f"[{e(P[0])},{e(P[1])}]" if P else "[0]" for P in points)))
    return (int(pari(f"{back}(R[1])")), int(pari(f"{back}(R[2])"))) if len(R) == 2 else None

def add(E, P, Q):
    if pari:
        return in_pari(E, "elladd({},{},{})", P, Q)
    if P is None or Q is None:
        return P or Q
    if Q == neg(E, P):
        return None
    (K, a, b), (x, y), (s, t) = E, P, Q
    if len(K) == 1:
        p = K[0]
        l = (t - y) * pow(s - x, -1, p) if x != s else (3 * x * x + a) * pow(2 * y, -1, p)
        z = (l * l - x - s) % p
        return z, (l * (x - z) - y) % p
    l = B.mul(*K, y ^ t, divide(K, x ^ s)) if x != s else x ^ B.mul(*K, y, divide(K, x))
    z = B.mul(*K, l, l) ^ l ^ x ^ s ^ a
    return z, B.mul(*K, l, x ^ z) ^ z ^ y

def divide(K, a):
    u, v, g, h = a, 2 ** K[0] + K[1], 1, 0
    while u != 1:
        j = u.bit_length() - v.bit_length()
        if j < 0:
            u, v, g, h, j = v, u, h, g, -j
        u, g = u ^ v << j, g ^ h << j
    return g

def mul(E, k, P):
    if pari:
        return in_pari(E, f"ellmul({{}},{{}},{k})", P)
    R = None
    for bit in bin(k)[2:]:
        R = add(E, R, R)
        R = add(E, R, P) if bit == "1" else R
    return R

def points(E):
    q = size(E[0])
    return [None] + [(x, y) for x in range(q) for y in range(q) if on(E, (x, y))]

def curve(rng, K):
    """A random smooth curve."""
    a, b = rng.randrange(size(K)), rng.randrange(size(K))
    return (K, a, b) if ((4 * a**3 + 27 * b * b) % K[0] if len(K) == 1 else b) else curve(rng, K)

SMALL = [(5,), (7,), (13,), (17,), (31,), (1, 1), (3, 3), (5, 5)]

if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]))
    print("fq-elements 3 => 0 1 2\nfq-elements b 1 1 => 0 1")
    for _ in range(int(sys.argv[2])):
        K = rng.choice(SMALL)
        q, E = size(K), curve(rng, K)
        n, Ps, head = rng.choice([q - 1, q, rng.randrange(q)]), points(E), f"{name(K)} {E[1]} {E[2]}"
        print(f"fq {name(K)} {n} =>", q, n if n < q else "fail", 0)
        print(f"card {head} =>", len(Ps))
        for _ in range(4):
            P, Q, k = rng.choice(Ps), rng.choice(Ps), rng.randrange(3 * q)
            print(f"add {head} {show(P, Q)} {k} =>",
                  show(add(E, P, Q), add(E, P, P), add(E, P, neg(E, Q)), None, neg(E, P), mul(E, k, P)))
            if len(K) == 2:
                print(f"binary-mul {head} {show(P)} {k} =>", show(mul(E, k, P)))
            R = rng.randrange(q), rng.randrange(q)
            print(f"on-curve {head} {show(P)} => 1\non-curve {head} {show(R)} =>", int(R in Ps))
