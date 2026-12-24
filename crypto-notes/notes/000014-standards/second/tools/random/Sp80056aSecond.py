#!/usr/bin/env python3
"""Sp80056aSecond.py SEED COUNT: every scheme, party and direction over small groups, where refusals are frequent, with
arithmetic written here. Diffie-Hellman, the MACs and key generation over approved groups are compared with OpenSSL,
hashlib and PyCryptodome. The inputs come from Python's Mersenne Twister."""
import hashlib, hmac, math, random, sys
from cryptography.hazmat.primitives import cmac
from cryptography.hazmat.primitives.asymmetric import dh, ec
from cryptography.hazmat.primitives.ciphers import algorithms
from Crypto.Hash import KMAC128, KMAC256
from curves_second import Poly
sys.set_int_max_str_digits(0)
rng = random.Random(int(sys.argv[1]))
out = lambda *words: print("second." + " ".join(map(str, words)))
x, word = lambda s: "x" + s.hex(), lambda s: "x" + s.encode().hex()
bits = lambda n, c: "b" + (f"{c:0{n}b}" if n else "")
clog = lambda b, n: next(k for k in range(9999) if b ** k >= n)
prime = lambda n: n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))

class Refused(Exception):
    pass

class FFC:
    def __init__(s):
        s.n = rng.choice([3, 5, 11, 17, 131, 257])
        s.size = rng.choice([p for p in range(2 * s.n + 1, 70000, 2 * s.n) if prime(p)])
        s.g = next(g for g in (pow(h, (s.size - 1) // s.n, s.size) for h in range(2, 99)) if g > 1)
        s.args = f"{word('ffc')} {s.size} {s.n} {s.g}"
    public = lambda s, k: (pow(s.g, k, s.size),)
    stray = lambda s: (rng.choice([-1, 0, 1, s.size - 1, s.size, rng.randrange(s.size)]),)
    valid = lambda s, y: 2 <= y[0] <= s.size - 2 and pow(y[0], s.n, s.size) == 1
    def secret(s, z):
        if z <= 1 or z == s.size - 1:
            raise Refused(4)
        return s.bytes(z)
    bytes = lambda s, *z: b"".join(c.to_bytes(-(-clog(2, s.size) // 8)) for c in z)
    dh = lambda s, k, y: s.secret(pow(y[0], k, s.size))
    def mqv(s, xa, yb, ra, ta, tb):
        w = clog(4, s.n)
        Ta, Tb = ta[0] % 2 ** w + 2 ** w, tb[0] % 2 ** w + 2 ** w
        return s.secret(pow(tb[0] * pow(yb[0], Tb, s.size), (ra + Ta * xa) % s.n, s.size))

class ECC(FFC):
    def __init__(s):
        s.F = rng.choice([None, Poly(0b10000011), Poly(0b1000010001)])
        s.size = s.F.q if s.F else rng.choice([101, 251, 257, 283])
        while True:
            s.a, s.b = rng.randrange(s.size), rng.randrange(1, s.size)
            if s.F or (4 * s.a ** 3 + 27 * s.b ** 2) % s.size:
                s.points = [(u, v) for u in range(s.size) for v in s.above(u)]
                order = len(s.points) + 1
                s.n = max(d for d in range(2, order + 1) if order % d == 0 and prime(d))
                s.h = order // s.n
                if s.n > 3 and s.h % s.n:
                    break
        s.g = next(P for P in (s.mul(s.h, Q) for Q in s.points) if P)
        s.args = f"{word('ecc')} {'b ' + s.F.args if s.F else s.size} {s.a} {s.b} {s.g[0]} {s.g[1]} {s.n} {s.h}"
    def above(s, u):
        if s.F:
            s.roots = getattr(s, "roots", None) or {s.F.mul(t, t) ^ t: t for t in range(s.size)}
            if u == 0:
                return [s.F.frob(s.b, s.F.m - 1)]
            t = s.roots.get(u ^ s.a ^ s.F.mul(s.b, s.F.inv(u), s.F.inv(u)))
            return [] if t is None else [s.F.mul(t, u), s.F.mul(t, u) ^ u]
        return [v for v in range(s.size) if (v * v - u ** 3 - s.a * u - s.b) % s.size == 0]
    def add(s, P, Q):
        if not P or not Q:
            return P or Q
        (a, b), (c, d), p = P, Q, s.size
        if s.F:
            if a == c and d == a ^ b:
                return None
            l = a ^ s.F.mul(b, s.F.inv(a)) if a == c else s.F.mul(b ^ d, s.F.inv(a ^ c))
            u = s.F.mul(l, l) ^ l ^ a ^ c ^ s.a
            return u, s.F.mul(l, a ^ u) ^ u ^ b
        if a == c and (b + d) % p == 0:
            return None
        l = (3 * a * a + s.a) * pow(2 * b, -1, p) if a == c else (d - b) * pow(c - a, -1, p)
        u = (l * l - a - c) % p
        return u, (l * (a - u) - b) % p
    def mul(s, k, P):
        R = None
        for _ in range(k % (len(s.points) + 1)):
            R = s.add(R, P)
        return R
    public = lambda s, k: s.mul(k, s.g)
    stray = lambda s: rng.choice([rng.choice(s.points), (s.g[0] + s.size, s.g[1]), (s.g[0], s.g[1] + s.size), (s.g[0], s.g[1] ^ 1)])
    valid = lambda s, Q: Q in s.points and s.mul(s.n, Q) is None
    def secret(s, P):
        if P is None:
            raise Refused(4)
        return s.bytes(P[0])
    dh = lambda s, k, Q: s.secret(s.mul(s.h * k, Q))
    def avf(s, Q):
        half = -(-clog(2, s.n) // 2)
        return Q[0] % 2 ** half + 2 ** half
    mqv = lambda s, ds, Qs, de, Qa, Qb: s.secret(s.mul(s.h * ((de + s.avf(Qa) * ds) % s.n), s.add(Qb, s.mul(s.avf(Qb), Qs))))

def both(D, s, e):
    zs = D.dh(*s)
    return D.dh(*e) + zs

# Tables 9 to 22, for U and V. Lower case is the party's own private key, and S, E are the other party's public keys.
TABLES = {
    (2, 2, 0): [lambda D, s, e, S, E: both(D, (s, S), (e, E))] * 2,
    (2, 2, 1): [lambda D, s, e, S, E: D.mqv(s, S, e, D.public(e), E)] * 2,
    (2, 0, 0): [lambda D, s, e, S, E: D.dh(e, E)] * 2,
    (1, 2, 0): [lambda D, s, e, S, E: both(D, (s, S), (e, S)), lambda D, s, e, S, E: both(D, (s, S), (s, E))],
    (1, 2, 1): [lambda D, s, e, S, E: D.mqv(s, S, e, D.public(e), S), lambda D, s, e, S, E: D.mqv(s, S, s, D.public(s), E)],
    (1, 1, 0): [lambda D, s, e, S, E: D.dh(e, S), lambda D, s, e, S, E: D.dh(s, E)],
    (0, 2, 0): [lambda D, s, e, S, E: D.dh(s, S)] * 2}
# The directions that 6.1.1.5 to 6.3.3 describe, with EphemData of U and V: a key, a nonce or Null.
DATA = {(2, 2): ["kk"] * 4, (2, 0): ["kk"], (1, 2): ["k-", "kn", "k-", "kn"], (1, 1): ["k-", None, "k-"],
        (0, 2): ["n-", "nn", "n-", "nn"]}

def mac():
    kind = rng.randrange(3)
    if kind == 0:
        name, h = rng.choice([("SHA-1", "sha1"), ("SHA-512/224", "sha512_224"), ("SHA-384", "sha384"), ("SHA3-256", "sha3_256")])
        return word("HMAC-" + name), rng.randrange(14, 65), lambda k, m: hmac.digest(k, m, h), 8 * hashlib.new(h).digest_size, 256
    if kind == 1:
        n, (name, K, top) = rng.randrange(8, 40), rng.choice([("KMAC128", KMAC128, 128), ("KMAC256", KMAC256, 256)])
        return (f"{word(name)} {8 * n}", rng.randrange(32, 65),
                lambda k, m: K.new(key=k, data=m, mac_len=n, custom=b"KC").digest(), 8 * n, top)
    n = rng.choice([16, 24, 32])
    def aes(k, m):
        c = cmac.CMAC(algorithms.AES(k)); c.update(m); return c.finalize()
    return word(f"CMAC-AES{8 * n}"), n, aes, 128, 8 * n

def transaction(D, scheme, d, a):
    i, j, _ = scheme
    data = (DATA[i, j] + [None] * 4)[d]
    head = f"{D.args} {i} {j} {scheme[2]} {d} {a} 1"
    if not data:
        return out("actions", head, 8, "=> fail")
    s, e, s2, e2 = (rng.randrange(1, D.n) for _ in range(4))
    S, E, nonces = D.public(s2), rng.choice([D.public(e2)] * 4 + [D.stray(), None]), [rng.randbytes(3), rng.randbytes(4)]
    lost = data[1 - a] == "n" and rng.random() < .1
    show = lambda Q: " ".join(map(str, Q))
    view = " ".join([f"{s} {show(D.public(s))}" * (j > 1 - a), f"{e} {show(D.public(e))}" * (i > a), x(nonces[a]) * (data[a] == "n"),
                     show(S) * (j > a), (show(E) if E else "fail") * (i > 1 - a),
                     ("fail" if lost else x(nonces[1 - a])) * (data[1 - a] == "n")])
    name, n, f, size, _ = mac()
    ids, texts, rest, t = [rng.randbytes(2), rng.randbytes(3)], [rng.randbytes(rng.randrange(3)) for _ in "uv"], rng.randrange(9), 64
    kdm = f"{word('one')} {word('SHA-256')} 0 1 x01 {x(ids[0])} {x(ids[1])} x02 {view}"
    try:
        if i > 1 - a and not (E and D.valid(E)):
            raise Refused(3 if E else 2)
        if lost:
            raise Refused(2)
        Z = TABLES[scheme][a](D, s, e, S, E)
    except Refused as why:
        return out("actions", head, 8, kdm, "=> fail", *why.args)
    eph = [{"k": lambda: D.bytes(*(D.public(e) if p == a else E)), "n": lambda: nonces[p], "-": bytes}[data[p]]() for p in (0, 1)]
    info = b"\1" + ids[0] + eph[0] + ids[1] + eph[1] + b"\2"
    dkm = b"".join(hashlib.sha256(c.to_bytes(4) + Z + info).digest() for c in (1, 2, 3))[:n + rest]
    out("actions", head, 8 * len(Z), word("Z"), view, "=>", x(Z), *map(x, eph))
    out("actions", head, 8, word("Z"), view, "=>", "fail 5" if len(Z) > 1 else " ".join(map(x, [Z, *eph])))
    tag = lambda p: f(dkm[:n], b"KC_%d_%c" % (1 + d // 3, b"UV"[p]) + ids[p] + ids[1 - p] + eph[p] + eph[1 - p] + texts[p])[:t // 8]
    head += f" {name} {8 * n} {t} {' '.join(map(x, ids + texts))} {8 * rest} {kdm}"
    if d >> a & 1:
        out("provide", head, "=>", x(tag(a)))
    if d >> 1 - a & 1:
        out("accept", head, x(tag(1 - a)), "=>", x(dkm[n:]))
        out("accept", head, x(tag(a)), "=> fail 6")
    else:
        out("accept", head, "=>", x(dkm[n:]))

def generate(args, n, N, public):
    """Both methods for keys below min(2^N, n), after arguments that pass the checks."""
    M, c = min(2 ** N, n), rng.getrandbits(N + 64)
    out("extraBits", args, bits(N + 64, c), "=>", c % (M - 1) + 1, *public(c % (M - 1) + 1))
    out("extraBits", args, "fail => fail 1")
    out("candidates", args, 3, bits(N, 2 ** N - 1), bits(N, M - 1), bits(N, M - 2), "=>", M - 1, *public(M - 1))
    out("candidates", args, 2, bits(N, M - 1), "fail => fail 1")
    out("candidates", args, 1, bits(N, 0), "=> 1", *public(1))

def item():
    if rng.random() < .5:
        n = rng.randrange(6)
        s = bits(n, rng.getrandbits(n))
        return s, s[1:], False
    w, data = rng.randrange(2, 20), rng.randbytes(rng.randrange(4))
    return f"{w} {x(data)}", bits(w, len(data))[1:] + bits(8 * len(data), int.from_bytes(data))[1:], True

der = lambda tag, c: bytes([tag, len(c)] if len(c) < 128 else [tag, 0x81, len(c)]) + c
p = 2 ** 2048 - 2 ** 1984 + (sum((1 << 1990) // math.factorial(k) for k in range(400)) >> 72) * 2 ** 64 + 560316 * 2 ** 64 - 1
group = dh.DHParameterNumbers(p, 2, p // 2)
N = rng.randrange(224, 2048)
generate(f"{word('ffdhe2048')} {N} 112", p // 2, N, lambda k: (pow(2, k, p),))
generate(f"{word('ffdhe2048')} 2047 112", p // 2, 2047, lambda k: (pow(2, k, p),))
for N, s in (223, 112), (224, 112), (2047, 112), (2048, 112), (256, 128), (224, 111):
    ok = s == 112 and 224 <= N <= 2047
    out("choices", word("ffdhe2048"), N, s, "=>", int(ok), 0)
    if not ok:
        out("extraBits", word("ffdhe2048"), N, s, "fail => fail 0")
        out("candidates", word("ffdhe2048"), N, s, "0 => fail 0")
a, b = (dh.DHPrivateNumbers(k, dh.DHPublicNumbers(pow(2, k, p), group)) for k in (rng.getrandbits(300), rng.getrandbits(300)))
out("DH", word("ffdhe2048"), a.x, b.public_numbers.y, "=>", x(a.private_key().exchange(b.public_numbers.public_key())))
for y in 1, 2, p - 2, p - 1:
    out("validate", word("ffdhe2048"), 0, y, "=>", y if 1 < y < p - 1 else "fail 3")
    out("validate", word("ffdhe2048"), 1, y, "=>", y if y == 2 else "fail 3")
name, curve, s = rng.choice([("P-224", ec.SECP224R1(), 112), ("P-256", ec.SECP256R1(), 128)])
point = lambda k: (lambda Q: (Q.x, Q.y))(ec.derive_private_key(k, curve).public_key().public_numbers())
generate(f"{word(name)} {s}", curve.group_order, curve.key_size, point)
out("extraBits", word(name), s + 1, "fail => fail 0")
out("candidates", word("P-192"), 112, "0 => fail 0")
a, b = (ec.derive_private_key(rng.randrange(1, 2 ** 200), curve) for _ in "ab")
out("DH", word(name), a.private_numbers().private_value, *point(b.private_numbers().private_value), "=>",
    x(a.exchange(ec.ECDH(), b.public_key())))

for _ in range(int(sys.argv[2])):
    for D in FFC(), ECC():
        for scheme in TABLES:
            for d in range(4):
                transaction(D, scheme, d, rng.randrange(2))
        k, Q = rng.randrange(D.n + 2), D.stray()
        out("validate", D.args, 1, *Q, "=>", *(Q if D.valid(Q) else ["fail 3"]))
        out("pair", D.args, 2, k, *D.public(1), "=>", int(1 <= k < min(4, D.n)), int(k % D.n == 1))
        out("strength", D.args, "=> fail")
    out("avf", D.args, *D.g, "=>", D.avf(D.g))
    out("validate", D.args, 0, "fail => fail 3")
    out("validate", D.args, 0, *Q, "=>", *(Q if Q in D.points else ["fail 3"]))
    if D.F:
        out("validate", D.args, 0, bits(D.F.m + 1, D.g[0]), D.g[1], "=> fail 3")
        out("element b", D.F.args, D.g[0], "=>", D.g[0], x(D.bytes(D.g[0])))
    p, q, g = rng.choice([7, 9, 11, 23]), rng.choice([2, 3, 5, 10, 11]), rng.randrange(25)
    out("valid", word("ffc"), p, q, g, "=>", int(prime(p) and prime(q) and q > 2 and 1 < g < p and pow(g, q, p) == 1))
    n = rng.choice([rng.getrandbits(rng.randrange(1, 70)), 2 ** rng.randrange(70) + rng.randrange(-1, 2)])
    out("lengths", n, "=>", n.bit_length(), clog(2, n), clog(4, n), clog(256, n))
    k = rng.randrange(10)
    out("integerToBytes", n, k, "=>", x(n.to_bytes(k)) if n < 256 ** k else "fail")
    out("bitsToInteger", bits(70, n), "=>", n)
    out("T", k, bits(5, n % 32), "=>", bits(5, n % 32)[:k + 1])
    fields = [[item() for _ in range(rng.randrange(3))] for _ in range(5)]
    fields[3:] = [rng.choice([f, None]) for f in fields[3:]]
    need = [rng.choice([f[:1], [item()]]) for f in fields[1:3]]
    words = lambda f: "fail" if f is None else " ".join([str(len(f))] + [i[0] for i in f])
    join = lambda f: "".join(i[1] for i in f or [])
    ok = all(map(join, fields[:3])) and all(i in f for r, f in zip(need, fields[1:]) for i in r) and all(
        i[2] for f in fields[3:] for i in f or [])
    out("concatenation", *map(words, fields + need), "=> b" + "".join(map(join, fields)), int(ok))
    parts = [rng.randbytes(rng.randrange(40)) for _ in range(3)] + [rng.choice([None, rng.randbytes(9)]) for _ in "ab"]
    out("asn1", *("fail" if s is None else x(s) for s in parts), "=>", x(der(0x30, b"".join(der(4, s) for s in parts if s is not None))))
    name, n, _, size, top = mac()
    mu = 8 * n if "434d4143" in name else rng.choice([111, 112, 128, 129, 256, 512, 513])
    for t in 63, 64, size, size + 1:
        for target in 80, 112, 128, 129, 192, 193, 256, 257:
            ok = max(target, 112) <= min(top, mu) and mu <= 512 and 64 <= t <= size
            out("mac", name, mu, t, "x x x x", target, "=>", size, top, int(ok))
