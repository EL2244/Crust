#!/usr/bin/env python3
"""Sec1Second.py SEED COUNT: vectors on random inputs over small fields, from curves_second.py, hashlib and, if it is
installed, the package cryptography (AES, CMAC, key wrap and the key derivation function)."""
import hashlib, hmac, random, sys
from math import isqrt
from curves_second import *
try:
    from cryptography.hazmat.primitives import cmac, hashes, keywrap
    from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
    from cryptography.hazmat.primitives.kdf.x963kdf import X963KDF
except ImportError:
    Cipher = None
rng = random.Random(int(sys.argv[1]))
out = lambda op, args, res: print(f"second.{op} {args} => {res}")
acc = lambda v: "b0" if v is None else hexs(v)
HASHES = {160: "sha1", 224: "sha224", 256: "sha256", 384: "sha384", 512: "sha512"}
be = lambda x, n: x.to_bytes(n, "big")
num = lambda s: int.from_bytes(s, "big")
clog = lambda n: max(n - 1, 0).bit_length()

def domain():
    """A curve over a small field with a subgroup of prime order and a cofactor below 9."""
    while True:
        if rng.randrange(2):
            F = Poly(rng.choice([0b100101, 0b10000011, 0x211, 0x805]))
            E, K = Binary(F, rng.randrange(F.q), rng.randrange(1, F.q)), F.args
        else:
            p = rng.choice([29, 101, 241, 251, 257, 769])
            E, K = Prime(p, rng.randrange(p), rng.randrange(p)), f"0 {p}"
            if (4 * E.a ** 3 + 27 * E.b ** 2) % p == 0:
                continue
        card = 1 + sum(len(E.ys(x)) for x in range(E.q))
        for h in range(1, 9):
            n = card // h
            if card % h == 0 and is_prime(n) and n > 8 and (G := E.mul(h, point(E, rng))):
                E.K, E.G, E.n, E.h, E.mlen = K, G, n, h, (clog(E.q) + 7) // 8
                E.curve = f"{K} {E.a} {E.b}"
                E.T = f"{E.curve} {show(G)} {n} {h}"
                return E

def ybit(E, P):
    return P[1] & 1 if isinstance(E, Prime) else E.F.mul(P[1], E.F.inv(P[0])) & 1
def encode(E, P, c):
    return b"\0" if P is None else bytes([2 + ybit(E, P)]) + be(P[0], E.mlen) if c else b"\4" + be(P[0], E.mlen) + be(P[1], E.mlen)
def lift(E, x, t):
    ys = E.ys(x)
    return ys and (x, ys.get(t, ys.get(0)))
def decode(E, M):
    """A list with the point, or an empty list."""
    l = E.mlen
    if M == b"\0":
        return [None]
    if len(M) == l + 1 and M[0] in (2, 3) and num(M[1:]) < E.q and (P := lift(E, num(M[1:]), M[0] - 2)):
        return [P]
    P = num(M[1:l + 1]), num(M[l + 1:])
    return [P] if len(M) == 2 * l + 1 and M[0] == 4 and max(P) < E.q and E.on(P) else []
def H(h, M):
    return (hashlib.new(HASHES[h], M) if h < 1000 else hashlib.sha1(M)).digest() if h < 1000 or len(M) < h - 1001 else None
def kdf(h, Z, n, I):
    if h > 1000 and len(Z) + len(I) + 4 >= h - 1001:
        return None
    if Cipher and h < 1000 and n:
        return X963KDF(getattr(hashes, HASHES[h].upper())(), n, I).derive(Z)
    return b"".join(H(h, Z + be(i, 4) + I) for i in range(1, n // 20 + 2))[:n]
MACS = [(160, 20), (160, 10), (224, 14), (224, 28), (256, 16), (256, 32), (384, 24), (384, 48), (512, 32), (512, 64), (128, 16), (192, 16), (256, 16)]
def mac(i, K, M):
    if i < 10:
        return hmac.digest(K, M, HASHES[MACS[i][0]])[:MACS[i][1]]
    c = cmac.CMAC(algorithms.AES(K)); c.update(M)
    return c.finalize()
enclen = lambda i, n: n if i == 0 else 16 + 8 * ((i - 1) % 3)
def enc(i, K, M, dec=False):
    if i == 0:
        return bytes(a ^ b for a, b in zip(K, M))
    if not M or i < 4 and len(M) % 16:
        return None
    c = Cipher(algorithms.AES(K), (modes.CBC if i < 4 else modes.CTR)(bytes(16)))
    return (c.decryptor() if dec else c.encryptor()).update(M)
def digest(E, h, M):
    d = H(h, M)
    return d and num(d) >> max(0, 8 * len(d) - clog(E.n))
def dh(E, c, d, Q):
    P = E.mul(d * (E.h if c else 1), Q)
    return P and P[0]
def mqv(E, d1, d2, Q, Q1, Q2):
    f = (clog(E.n) + 1) // 2
    bar = lambda P: P[0] % 2 ** f + 2 ** f
    P = E.mul(E.h * ((d2 + bar(Q) * d1) % E.n), E.add(Q2, E.mul(bar(Q2), Q1)))
    return P and P[0]
def verify(E, h, Q, M, r, s):
    e = digest(E, h, M)
    if not (0 < r < E.n and 0 < s < E.n) or e is None:
        return False
    w = pow(s, -1, E.n)
    R = E.add(E.mul(e * w % E.n, E.G), E.mul(r * w % E.n, Q))
    return R is not None and R[0] % E.n == r
def recover(E, h, ok, M, r, s):
    for j in range(E.h + 1):
        x = r + j * E.n
        if x < E.q and (R := lift(E, x, 0)) and E.mul(E.n, R) is None:
            if (e := digest(E, h, M)) is None:
                return []
            for R in (R, E.neg(R)):
                if ok(Q := E.mul(pow(r, -1, E.n), E.add(E.mul(s, R), E.neg(E.mul(e, E.G))))):
                    return [Q]
    return []
def tlv(t, c):
    l = len(c)
    return bytes([t]) + (bytes([l]) if l < 128 else bytes([0x80 + (k := (l.bit_length() + 7) // 8)]) + be(l, k)) + c
seq = lambda *c: tlv(0x30, b"".join(c))
integer = lambda i: tlv(2, be(i, i.bit_length() // 8 + 1))

for _ in range(int(sys.argv[2])):
    n = rng.randrange(40); x = rng.randrange(2 ** n); l = rng.randrange(6)
    out("ceilLog2", x, clog(x)); out("ceilLog2", 2 ** n, n)
    out("bitsToOctets", bits(x, n), hexs(be(x, (n + 7) // 8)))
    out("integerToOctets", f"{x} {l}", hexs(be(x, l)) if x < 256 ** l else "fail")
    M = rng.randbytes(l)
    out("octets", hexs(M), f"{bits(num(M), 8 * l)} {num(M)}")
    q, n = rng.randrange(999), rng.randrange(1, 99)
    out("hasseCofactor", f"{q} {n}", max(h for h in range(1100) if h * n <= q + 1 or (h * n - q - 1) ** 2 <= 4 * q))
    n, r = rng.choice([(1000, 709), (1000, 701), (1000, 713)]); k = r * rng.randrange(3) + rng.choice([0, 0, 1])
    out("largeFactor", f"{n} {k} {r}", bit(r == 709 and k % r == 0))
    n = rng.randrange(1, 40); m = clog(max(n - 1, 0)) + rng.randrange(-1, 3); m = max(m, 0)
    Bs = [rng.randrange(2 ** m) for _ in range(rng.randrange(3))]
    good = [1 + b % (n - 1) for b in Bs if n > 1 and b < 2 ** m // (n - 1) * (n - 1)]
    out("randomNumber", f"{n} {m} " + " ".join(bits(b, m) for b in Bs), "b0" if n < 2 or m < clog(n - 1) else good[0] if good else "fail")

    E = domain(); n, T, l = E.n, E.T, E.mlen
    key = lambda: rng.randrange(1, n)
    P, Q, k = point(E, rng), point(E, rng), rng.randrange(2 * E.q)
    res = [E.add(P, Q), E.add(P, P), None, P, Q, None, E.neg(P), None, E.mul(k, P)]
    out("group", f"{E.curve} {show(P)} {show(Q)} {k}", " ".join(map(show, res)) + " b1")
    card = n * E.h + rng.choice([0, 1])
    out("orders", f"{E.curve} {show(P)} {n} {E.h} {card}", bit(card == n * E.h and E.mul(n, P) is None))
    out("elementToOctets", f"{E.K} {P[0]}", hexs(be(P[0], l)))
    x = rng.choice([rng.randrange(256 ** l), E.q - 1, E.q % 256 ** l])
    out("octetsToElement", f"{E.K} {hexs(be(x, l))}", x if x < E.q else "fail")
    for R in (P, None, (0, P[1])):
        out("pointToOctets", f"{E.K} {show(R)}", f"{hexs(encode(E, R, 1))} {hexs(encode(E, R, 0))}")
    two = next((x for x in range(E.q) if len(E.ys(x)) == 1), 0)
    for M in (encode(E, P, 0), encode(E, P, 1), b"\0", b"", b"\0\0", b"\3" + be(two, l), b"\2" + be(two, l), b"\4" + rng.randbytes(l),
              bytes([rng.randrange(6)]) + encode(E, P, rng.randrange(2))[1:], b"\2" + rng.randbytes(l), encode(E, P, 1) + b"\0",
              b"\4" + be(P[0], l) + be(rng.randrange(E.q), l), b"\4" + be(P[0], l) + be((P[1] + E.q) % 256 ** l, l)):
        out("octetsToPoint", f"{E.curve} {hexs(M)}", show(r[0]) if (r := decode(E, M)) else "b0")
    for R in (P, E.G, None, (P[0] + E.q, P[1]), (P[0], P[1] - E.q), (P[0], P[1] ^ 1)):
        on = R is not None and 0 <= min(R) and max(R) < E.q and E.on(R)
        out("partialValidation", f"{T} {show(R)}", show(R) if on else "b0")
        out("validation", f"{T} {show(R)}", show(R) if on and E.mul(n, R) is None else "b0")
    h = rng.choice(list(HASHES) + [1090, 1100]); near = lambda k: rng.randbytes(max(0, h % 1000 - k + rng.randrange(-3, 2)) % 200)
    M = near(0)
    out("hash", f"{h} {hexs(M)}", acc(H(h, M)))
    S = rng.choice([rng.randbytes(20), b"\xff" * 4, near(12)])
    res, c = None, 1
    while res is None:
        d = H(h, b"Base point\1" + be(c, (c.bit_length() + 7) // 8) + S)
        res = "b0" if d is None else (R := lift(E, num(d) % E.q, num(d) % (2 * E.q) // E.q)) and show(E.mul(E.h, R)) or None
        c += 1
    out("pointSelection", f"{E.curve} {h} {hexs(S)} {E.h}", res)
    for K, q in ((E.K, E.q), rng.choice([(f"0 {2 ** 160 + 7}", 2 ** 160 + 7), ("321 1", 2 ** 321), ("161 1", 2 ** 161), (f"0 {2 ** 521 - 1}", 2 ** 521 - 1)])):
        ds = [H(h, be((num(S) + j) % 256 ** len(S), len(S))) for j in range((clog(q) - 1) // (8 * len(H(h, b""))) + 1)]
        r = None if None in ds else num(b"".join(ds)) % 2 ** (clog(q) - q % 2)
        out("seedElement", f"{K} {h} {hexs(S)}", opt(r))
        a = rng.choice([0, rng.randrange(q), rng.randrange(q)])
        b = r or None
        if q % 2 and b:
            b = min(sqrt(a ** 3 * pow(r, -1, q), q), default=None) if a and (4 * r + 27) % q else None
        out("curveSelection", f"{K} {h} {hexs(S)} {a}", opt(b))
    d, d2, c = key(), key(), rng.randrange(2)
    pub = E.mul(d, E.G)
    out("keyPair", f"{T} {d}", show(pub))
    low = E.mul(n, P) or P
    for R in (P, low):
        out("diffieHellman", f"{T} b{c} {d} {show(R)}", opt(dh(E, c, d, R)))
    R = rng.choice([point(E, rng), low]); Q1 = rng.choice([Q, low])
    out("associate", f"{T} {show(P)}", P[0] % 2 ** ((clog(n) + 1) // 2) + 2 ** ((clog(n) + 1) // 2))
    out("MQV", f"{T} {d} {d2} {show(P)} {show(Q1)} {show(R)}", opt(z := mqv(E, d, d2, P, Q1, R)))
    I, L = near(4 + l), rng.randrange(70)
    derive = lambda z, L, I: None if z is None else kdf(h, be(z, l), L, I)
    out("ECMQV", f"{T} {h} {d} {d2} {show(P)} {show(Q1)} {show(R)} {L} {hexs(I)}", acc(derive(z, L, I)))
    out("ECDH", f"{T} {h} b{c} {d} {show(R)} {L} {hexs(I)}", acc(derive(dh(E, c, d, R), L, I)))
    out("X963KDF", f"{h} {hexs(S)} {L} {hexs(I)}", acc(kdf(h, S, L, I)))

    e = digest(E, h, M)
    out("messageInteger", f"{T} {h} {hexs(M)}", opt(e))
    s = key()
    ks, crit = [key() for _ in range(40)], rng.choice([1, 1, 2])
    for i, k in enumerate(ks):
        r = E.mul(k, E.G)[0] % n
        if r and r % crit == 0 and (e is None or (s := pow(k, -1, n) * (e + r * d) % n)):
            out("sign", f"{T} {h} {d} {hexs(M)} {crit} " + " ".join(map(str, ks[:i + 1])), "b0" if e is None else f"{r} {s}")
            break
    for r2, s2 in ((r, s), (r, n - s), (r + n, s), (r, s + n), (0, s), (r, 0), (-r, s), (key(), s), (-(e or 0) * pow(d, -1, n) % n, s)):
        v = bit(verify(E, h, pub, M, r2, s2))
        out("verify", f"{T} {h} {show(pub)} {hexs(M)} {r2} {s2}", v)
        out("alternativeVerify", f"{T} {h} {d} {hexs(M)} {r2} {s2}", v)
    if r and s:
        for x in (pub[0], P[0], "fail"):
            res = recover(E, h, lambda Q: show(Q).split()[0] == str(x), M, r, s)
            out("recover", f"{T} {h} {x} {hexs(M)} {r} {s}", show(res[0]) if res else "b0")
    i = next(i for i, k in enumerate(ks) if E.mul(k, E.G)[0] % n)
    r, s = E.mul(ks[i], E.G)[0] % n, key()
    M2 = I + be(r, (r.bit_length() + 7) // 8) + be(s, (s.bit_length() + 7) // 8)
    if (e := digest(E, h, M2)) is None:
        res = "b0"
    else:
        d3 = pow(r, -1, n) * (s * ks[i] - e) % n
        res = f"{d3} {show(E.mul(d3, E.G))} {hexs(M2)}" if d3 and recover(E, h, lambda Q: Q == E.mul(d3, E.G), M2, r, s) else "b0"
    out("selfSign", f"{T} {h} {hexs(I)} {s} " + " ".join(map(str, ks[:i + 1])), res)

    a, b = rng.randrange(13 if Cipher else 10), rng.choice([0, 0, rng.randrange(7)]) if Cipher else 0
    K, M = rng.randbytes(MACS[a][0] // 8), rng.randbytes(rng.choice([0, 16, 32, 48, rng.randrange(50)]))
    out("tagging", f"{a} {hexs(K)} {hexs(M)}", hexs(D := mac(a, K, M)))
    for D2 in (D, D[:-1], D + b"\0", bytes([D[0] ^ 1]) + D[1:]):
        out("checking", f"{a} {hexs(K)} {hexs(M)} {hexs(D2)}", bit(D2 == D))
    K = rng.randbytes(enclen(b, len(M)))
    out("encryption", f"{b} {hexs(K)} {hexs(M)}", acc(enc(b, K, M)))
    out("decryption", f"{b} {hexs(K)} {hexs(M)}", acc(enc(b, K, M, True)))
    comp, back, I2, k = rng.randrange(2), rng.randrange(2), rng.randbytes(rng.randrange(4)), key()
    S = f"{T} {h} {a} {b} b{c} b{comp} b{back}"
    def keys(z, n):
        el, ml = enclen(b, n), MACS[a][0] // 8
        K = derive(z, el + ml, I)
        return K and ((K[ml:], K[:ml]) if b == 0 and not back else (K[:el], K[el:]))
    def seal(R, z):
        K = keys(z, len(M))
        EM = K and enc(b, K[0], M)
        return None if EM is None else (encode(E, R, comp), EM, mac(a, K[1], EM + I2))
    for V in (pub, low):
        C = seal(E.mul(k, E.G), dh(E, c, k, V))
        out("encrypt", f"{S} {show(V)} {hexs(M)} {hexs(I)} {hexs(I2)} {k}", acc(C and b"".join(C)))
    for R in (E.mul(k, E.G), P, low):
        if C := seal(R, dh(E, c, d, R)):
            ok = M if c or E.mul(n, R) is None else None
            out("decrypt", f"{S} {d} {hexs(b''.join(C))} {hexs(I)} {hexs(I2)}", acc(ok))
            out("decrypt", f"{S} {d} {' '.join(map(hexs, C))} {hexs(I)} {hexs(I2)}", acc(ok))
            for bad in (b"", C[0], C[0] + C[2][1:], b"\0" + C[1] + C[2], b"\5" + b"".join(C)[1:], b"".join(C) + b"\0"):
                out("decrypt", f"{S} {d} {hexs(bad)} {hexs(I)} {hexs(I2)}", "b0")
            out("decrypt", f"{S} {d} x00 {hexs(C[1])} {hexs(C[2])} {hexs(I)} {hexs(I2)}", "b0")
            out("decrypt", f"{S} {d} {hexs(b''.join(C))} {hexs(I)} {hexs(I2 + b'0')}", "b0")
    if Cipher:
        w = rng.randrange(3); K, C = rng.randbytes(16 + 8 * w), rng.randbytes(rng.choice([0, 8, 16, 17, 24, 32]))
        wrap = lambda K, C: keywrap.aes_key_wrap(K, C) if K and len(C) > 15 and len(C) % 8 == 0 else None
        out("wrapping", f"{w} {hexs(K)} {hexs(C)}", acc(W := wrap(K, C)))
        out("unwrapping", f"{w} {hexs(K)} {hexs(W or C)}", acc(W and C))
        out("unwrapping", f"{w} {hexs(K)} {hexs(C + C)}", "b0")
        W = wrap(derive(dh(E, 0, d, P), len(K), b""), C)
        out("transport", f"{T} {h} {w} {d} {show(P)} {hexs(C)} {hexs(W or C)}", f"{acc(W)} {acc(W and C)}")

    xs = [rng.choice([None, rng.randbytes(rng.randrange(3))]) for _ in range(4)]
    arg, D = rng.choice([("fail", b"\5\0"), ("34", bytes.fromhex("06052b81040022")), ("x07", b"\4\1\7")])
    o = [tlv(4, x) for x in xs if x is not None]
    tag = lambda k: b"".join(tlv(0xa0 + i, tlv(4, x)) for i, x in enumerate(xs[:k]) if x is not None)
    res = [seq(D, seq(*o)), seq(D, seq(*o), tlv(0xa0, seq(b"\6\1\x2a", seq(*o)))), seq(D, seq(), tlv(0xa1, seq(*[seq(b"\2\1\7", v) for v in o]))),
           seq(tag(3)), seq(tag(2)), seq(*[tlv(4, x or b"") for x in xs[:3]]),
           seq(seq(b"\6\1\x2a", b"" if xs[0] is None else tlv(4, xs[0])), tag(4)), seq(*[tlv(0xa0 + i, D) for i in range(5)])]
    out("syntax", arg + " " + " ".join("fail" if x is None else hexs(x) for x in xs), " ".join(map(hexs, res)))
    out("ECPrivateKey", f"{T} {d}", hexs(seq(b"\2\1\1", tlv(4, be(d, (clog(n) + 7) // 8)))))
    out("ECPrivateKey", f"{T} {d} {arg}", hexs(seq(b"\2\1\1", tlv(4, be(d, (clog(n) + 7) // 8)), tlv(0xa0, D))))
    out("ECDSA-Signature", f"{r} {s}", hexs(seq(integer(r), integer(s))))
    out("ECDSA-Signature", f"{r} {s} {d} x01", hexs(seq(integer(r), integer(s), integer(d), b"\4\1\1")))
    out("ECDSA-Signature", f"x02 {s}", hexs(tlv(0xa0, seq(b"\4\1\2", integer(s)))))
