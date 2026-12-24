#!/usr/bin/env python3
"""Sp800186Second.py SEED COUNT: vectors on random inputs, mostly over small fields, from curves_second.py."""
import hashlib, random, sys
from math import gcd
from curves_second import *
rng = random.Random(int(sys.argv[1]))
out = lambda op, args, res: print(f"second.{op} {args} => {res}")
acc = lambda ok, P: show(P) if ok else "b0"
small = lambda n: rng.choice([0, 1, rng.randrange(n), rng.randrange(n), rng.randrange(n)])

def group(name, F):
    E = Binary(F, small(F.q), small(F.q))
    b = E.b
    E.b = b or F.one
    if name == "poly":
        P, Q = point(E, rng), point(E, rng)
    else:
        P, Q = rng.choices([(x, y) for x in range(F.q) for y in range(F.q) if E.on((x, y))], k=2)
    k = rng.randrange(2 * F.q)
    res = [E.add(P, Q), E.add(P, P), None, P, Q, E.neg(P), None, E.mul(k, P)]
    out(name + "-group", f"{F.args} {E.a} {b} {show(P)} {show(Q)} {k}", " ".join(map(show, res)) + f" {bit(b)} {bit(b)}")
    return E, P

def expand(s, name, v, n):
    d = len(s)
    h = b"".join(hashlib.new(name, ((int.from_bytes(s, "big") + i) % 256 ** d).to_bytes(d, "big")).digest() for i in range(v + 1))
    return int.from_bytes(h, "big") % 2 ** n

def order(add, zero, P):
    n, Q = 1, P
    while Q != zero:
        n, Q = n + 1, add(Q, P)
    return n

for _ in range(int(sys.argv[2])):
    F = Poly(rng.choice(FIELDS)); m = F.m
    a, b = small(F.q), small(F.q)
    root, tr, hf = F.sums(a)
    assert F.mul(root, root) == a and (tr or F.mul(hf, hf) ^ hf == a)
    out("poly", f"{F.args} {a} {b}", f"{a ^ b} {a ^ b} {F.mul(a, b)} {clmul(a, b)} {F.inv(a)} {F.mul(a, F.inv(b))} {root} {tr} "
        f"{hf} {'fail' if tr else hf} {bits(a, m)} {bit(a & 1)}")
    E, P = group("poly", F)
    t = P[0] and F.mul(P[1], F.inv(P[0])) & 1
    out("compressBinary", f"{F.args} {show(P)}", f"{P[0]} {t}")
    out("compressBinary", f"{F.args} fail", "fail")
    for x, t in ((P[0], t), (small(F.q), rng.randrange(2)), (0, 1), (P[0], 2), (P[0] + F.q, t)):
        y = E.ys(x).get(t) if x < F.q else None
        out("decompressBinary", f"{F.args} {E.a} {E.b} {x} {t}", acc(y is not None, (x, y)))
    out("decompressBinary", f"{F.args} {E.a} {E.b} fail", "fail")
    if m < 12:
        n = order(E.add, None, P) + rng.choice([0, 0, 1])
        for Q in (P, (P[0] + F.q, P[1]), (P[0], P[1] + F.q), (small(F.q), small(F.q)), None):
            on = Q is not None and max(Q) < F.q and E.on(Q)
            out("poly-validate", f"{F.args} {E.a} {E.b} {n} {show(Q)}", f"{acc(on, Q)} {acc(on and E.mul(n, Q) is None, Q)}")
    delta = [F.frob(a, i) for i in range(m)]
    y = 0
    for i in range(m):
        y ^= delta[i] * (b >> m - 1 - i & 1)
    out("to-polynomial", f"{F.args} {a} {b}", y)

    N = Normal(*rng.choice(BASES)); m = N.m
    a, b = small(N.q), small(N.q)
    root, tr, _ = N.sums(a)
    out("normal", f"{N.args} {a} {b}", f"{a ^ b} {a ^ b} {N.mul(a, b)} {N.mul(a, a)} {N.inv(a)} {N.mul(a, N.inv(b))} {root} {tr} "
        f"{bits((a << 1 | a >> m - 1) % N.q, m)}")
    y = 0
    for i in range(m):
        y ^= N.mul(*[a] * i) * (b >> i & 1)
    out("to-normal", f"{N.args} {a} {b}", y)
    n = m + rng.choice([0, 1, -1])
    out("normal-read", f"{N.args} {bits(a % 2 ** n, n)}", a if n == m else "fail")
    if m < 8:
        group("normal", N)
    name, d = rng.choice([("sha1", 20), ("sha256", 32)])
    seeds, k = [rng.choice([rng.randbytes(d), b"\xff" * d]) for _ in range(4)], rng.randrange(1, 4)
    good = [(s, c) for s in seeds if (c := expand(s, name, 0, m)) % k == 0]
    out("generateBinary", f"{N.args} {8 * d} {k} " + " ".join(map(hexs, seeds)),
        f"{hexs(good[0][0])} {good[0][1] ^ N.one} {good[0][1]}" if good else "fail")
    m, T, u = rng.choice([(161, 2, 322), (233, 2, 466), (321, 2, 642), (513, 2, 1026)])
    c = expand(seeds[0], name, (m - 1) // (8 * d), m); b = c ^ rng.choice([0, 1 << rng.randrange(m)])
    out("verifyBinary", f"{m} {T} {u} {b} {8 * d} {hexs(seeds[0])}", f"{c} {bit(b == c)}")

    p = rng.choice(PRIMES)
    sq = lambda v: bool(sqrt(v, p))
    inv = lambda v: pow(v, -1, p) if v % p else 0
    a, b = rng.choice([small(p), 2, p - 2, p - 3]), rng.choice([small(p), 2])
    if p < 300:
        tw = a and b and a != b and sq(a) and not sq(b)
        out("forms", f"{p} {a} {b}", f"{bit((4 * a ** 3 + 27 * b * b) % p)} {bit(b and a not in (2, p - 2))} {bit(tw)} {bit(tw and a == 1)}")
    res = [(a + 2) * inv(b), (a - 2) * inv(b), 2 * (a + b) * inv(a - b), 4 * inv(a - b), (3 - a * a) * inv(3 * b * b),
           (2 * a ** 3 - 9 * a) * inv(27 * b ** 3)]
    out("models", f"{p} {a} {b}", " ".join(str(v % p) for v in res))
    toW = lambda A, B, P: P and ((P[0] * inv(B) + A * inv(3 * B)) % p, P[1] * inv(B) % p)
    u, v = small(p), small(p)
    e = (0, p - 1) if u == v == 0 else (u * inv(v) % p, (u - 1) * inv(u + 1) % p)
    out("montgomery-maps", f"{p} {a} {b} {u} {v}", f"{show(e)} {show(toW(a, b, (u, v)))}")
    out("montgomery-maps", f"{p} {a} {b} fail", "0 1 fail")
    v = rng.choice([v, p - 1])
    M = None if (u, v) == (0, 1) else (0, 0) if (u, v) == (0, p - 1) else ((1 + v) * inv(1 - v) % p, (1 + v) * inv((1 - v) * u) % p)
    out("edwards-maps", f"{p} {a} {b} {u} {v}", f"{show(M)} {show(toW(res[2], res[3], M))}")
    out("inverse", f"{p} {a} {b}", f"{inv(a)} {inv(a) if b else 0}")
    out("chooseRoot", f"{p} {a}", f"{-a % p if a % 2 else a} {'fail' if a == 0 else a if a % 2 else p - a}")
    out("nonResidue", p, next(z for z in range(2, p) if not sq(z)))
    if not sq(a) or a == 0:
        out("tonelliShanks", f"{p} {a}", "0" if a == 0 else "fail")
    W = Prime(p, a, b)
    P = point(W, rng)
    out("compressPrime", f"{p} {show(P)}", f"{P[0]} {P[1] % 2}")
    out("compressPrime", f"{p} fail", "fail")
    for x, t in ((P[0], P[1] % 2), (P[0], 1 - P[1] % 2), (small(p), rng.randrange(2)), (P[0], 2), (P[0], -1), (p + P[0], 0), (-1, 0)):
        y = W.ys(x).get(t) if 0 <= x < p else None
        out("decompressPrime", f"{p} {a} {b} {x} {t}", acc(y is not None, (x, y)))
    out("decompressPrime", f"{p} {a} {b} fail", "fail")
    if b and (p % 4 == 3 or p % 8 == 5):
        w = a * inv(b) % p
        x = pow(w, (p + 1) // 4, p) if p % 4 == 3 else pow(w, (p + 3) // 8, p)
        x = x if x * x % p == w else x * pow(2, p // 4, p) % p
        out("sqrtRatio", f"{p} {a} {b}", x if sq(w) else "fail")
    if p < 300 and b and a != b and sq(a) and a and not sq(b) and (4 * a ** 3 + 27 * b * b) % p and a not in (2, p - 2):
        A, B = Prime(p, res[4], res[5]), Prime(p, *[v % p for v in ((3 - res[2] ** 2) * inv(3 * res[3] ** 2), (2 * res[2] ** 3 - 9 * res[2]) * inv(27 * res[3] ** 3))])
        on = [W.on, lambda Q: (b * Q[1] ** 2 - Q[0] ** 3 - a * Q[0] ** 2 - Q[0]) % p == 0,
              lambda Q: (a * Q[0] ** 2 + Q[1] ** 2 - 1 - b * Q[0] ** 2 * Q[1] ** 2) % p == 0]
        ed = lambda Q: None if Q == (0, 1) else toW(res[2], res[3], (0, 0) if Q[0] == 0 else ((1 + Q[1]) * inv(1 - Q[1]), (1 + Q[1]) * inv((1 - Q[1]) * Q[0])))
        ords = [lambda Q: order(W.add, None, Q), lambda Q: order(A.add, None, toW(a, b, Q)), lambda Q: order(B.add, None, ed(Q))]
        for i in range(3):
            Q = rng.choice([(x, y) for x in range(p) for y in range(p) if on[i]((x, y))])
            n = ords[i](Q) + rng.choice([0, 0, 1])
            for R in (Q, (Q[0] + p, Q[1]), (Q[0], Q[1] - p), (0, 1), None):
                ok = [R is not None and 0 <= min(R) and max(R) < p and f(R) for f in on]
                full = [ok[j] and n % ords[j](R) == 0 and (j < 2 or R != (0, 1)) for j in range(3)]
                out("validate", f"{p} {a} {b} {n} {show(R)}", " ".join(acc(c, R) for j in range(3) for c in (ok[j], full[j])))
    seeds, k = [rng.randbytes(d) for _ in range(6)], rng.randrange(1, 4)
    good = [(s, y) for s in seeds if (c := expand(s, name, 0, p.bit_length() - 1)) and (4 * c + 27) % p
            for y in sqrt(-27 * inv(c), p) if y % 2 == 0 and y % k == 0]
    out("generatePrime", f"{p} {8 * d} {k} " + " ".join(map(hexs, seeds)), f"{hexs(good[0][0])} {p - 3} {good[0][1]}" if good else "fail")
    p = rng.choice([2 ** 160 - 47, 2 ** 160 + 7, 2 ** 255 - 19, 2 ** 256 + 297, 2 ** 521 - 1]); l = p.bit_length()
    c = expand(seeds[0], name, (l - 1) // (8 * d), l - 1); b = min(sqrt(-27 * pow(c, -1, p), p), default=1)
    out("verifyPrime", f"{p} {b} {8 * d} {hexs(seeds[0])}", f"{c} {bit(b != 1)}")

    q, s = rng.randrange(99) * 2 + 1, rng.randrange(40)
    out("factorTwos", q << s, f"{q} {s}")
    a, b = rng.randrange(-50, 50), rng.randrange(1, 5)
    out("Round", f"{a} {b}", (2 * a + b) // (2 * b))
    p, m, x = rng.randrange(1, 999), rng.randrange(12), small(999)
    out("conversions", f"{p} {m} {x}", f"{x % p} {x % 2 ** m} {bits(x, m) if x < 2 ** m else 'fail'} {x.bit_length() or 'fail'}")
    out("bitsToInteger", bits(x, 12), x)
    for name, p in (("224", 2 ** 224 - 2 ** 96 + 1), ("256", 2 ** 256 - 2 ** 224 + 2 ** 192 + 2 ** 96 - 1), ("521", 2 ** 521 - 1),
                    ("384", 2 ** 384 - 2 ** 128 - 2 ** 96 + 2 ** 32 - 1), ("448", 2 ** 448 - 2 ** 224 - 1)):
        A = rng.choice([rng.randrange(p * p), rng.randrange(p * p), p * p - 1, p * p])
        out("reduce" + name, A, A % p if A < p * p else "fail")
    A = [rng.randrange(2 ** 64) for _ in range(10)]
    out("value25519", " ".join(map(str, A)), sum(w << -(-51 * i // 2) for i, w in enumerate(A)))
    # Koblitz curves whose order is 2 or 4 times a prime.
    f, a, n = rng.choice([(0x201b, 0, 2003), (0x805, 1, 991), (0x20009, 1, 65587), (1 << 19 | 0x27, 0, 130873),
                          (1 << 19 | 0x27, 1, 262543), (1 << 23 | 0x21, 0, 2095853), (1 << 23 | 0x21, 1, 4196903)])
    E = Binary(Poly(f), a, 1)
    P = None
    while P is None:
        P = E.mul(4 - 2 * a, point(E, rng))
    k = rng.randrange(n)
    out("koblitz", f"{E.F.args} {show(P)} {a} {rng.randrange(6, 12)} {k}", show(E.mul(k, P)))
    q, n, h = rng.choice([101, 128, 256, 100, 65537, 2 ** 13]), rng.choice([2003, 4099, 2063, 2051, 65537]), rng.choice([1, 4, 1024, 1025, 2003])
    card, o = h * n + rng.choice([0, 0, 0, 1]), n + rng.choice([0, 0, 0, 1])
    ok = (is_prime(q) or q in (128, 2 ** 13)) and card == h * n and is_prime(n) and gcd(h, n) == 1 and h <= 1024 and o == n \
        and card != q and all(pow(q, k, n) != 1 for k in range(1, 1024))
    out("criteria", f"{q} {card} {h} {n} {o}", bit(ok))
