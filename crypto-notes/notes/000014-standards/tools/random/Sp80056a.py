#!/usr/bin/env python3
"""Sp80056a.py SEED COUNT: vectors on random inputs. OpenSSL, as a command and through the package cryptography, gives
shared secrets, the one-step method and the MACs, and pycryptodome gives KMAC and DER. The schemes are composed on small groups."""
import math, random, subprocess, sys, tempfile
from Crypto.Hash import KMAC128, KMAC256
from Crypto.Util.asn1 import DerBitString, DerInteger, DerObjectId, DerOctetString, DerSequence
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.kdf.concatkdf import ConcatKDFHash
from Domain import add, curve, mul, name, on, points, size
from Rfc3526 import group
from Sp800108 import HASHES, bits, mac, octets

rng = random.Random(int(sys.argv[1]))
x = lambda b: "fail" if b is None else "x" + b.hex()
is_prime = lambda n: n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))
clog2 = lambda v: (v - 1).bit_length()
string = lambda v, q: v.to_bytes((clog2(q) + 7) // 8, "big")
some = lambda n: "".join(rng.choice("01") for _ in range(n))
draws = lambda l, *strings: " ".join(str(2**l + c) for c in strings)
SAFE = [group(f"{g}{b}").p for g in ("modp_", "ffdhe") for b in (2048, 3072)]

class FFC:
    """A small group. Keys are numbers."""
    names = "ffc-dhHybrid1 ffc-mqv2 ffc-dhEphem ffc-dhHybridOneFlow ffc-mqv1 ffc-dhOneFlow ffc-dhStatic".split()
    def __init__(s):
        s.n = rng.choice([3, 5, 7, 17, 31, 37, 127, 131, 257, 521])
        s.p = rng.choice([p for p in range(1, 40 * s.n, 2 * s.n) if is_prime(p)])
        s.g = next(g for h in range(2, s.p) if (g := pow(h, s.p // s.n, s.p)) != 1)
        s.head, s.all, s.show = f"{s.p} {s.n} {s.g}", range(s.p + 3), str
    public = lambda s, d: pow(s.g, d, s.p)
    partial = lambda s, y: 2 <= y <= s.p - 2
    valid = lambda s, y: s.partial(y) and pow(y, s.n, s.p) == 1
    out = lambda s, z: string(z, s.p) if 1 < z < s.p - 1 else None
    dh = lambda s, d, y: s.out(pow(y, d, s.p))
    def mqv(s, x, y, r, t, u):
        bar = lambda v: v % 2 ** -(-clog2(s.n) // 2) + 2 ** -(-clog2(s.n) // 2)
        return s.out(pow(u * pow(y, bar(u), s.p), (r + bar(t) * x) % s.n, s.p))

class ECC:
    """A small curve with a point of odd prime order."""
    names = "fullUnified fullMqv ephemeralUnified onePassUnified onePassMqv onePassDh staticUnified".split()
    def __init__(s):
        while True:
            K = rng.choice([(13,), (17,), (31,), (37,), (67,), (3, 3), (5, 5)])
            s.E, s.q = curve(rng, K), size(K)
            s.all = points(s.E)
            s.n = max(d for d in range(1, len(s.all) + 1) if len(s.all) % d == 0 and (d == 1 or is_prime(d)))
            s.h = len(s.all) // s.n
            s.g = mul(s.E, s.h, rng.choice(s.all))
            if s.n > 2 and s.g:
                break
        s.head = f"{name(K)} {s.E[1]} {s.E[2]} {s.show(s.g)} {s.n} {s.h}"
        s.all += [(s.g[0] + s.q, s.g[1]), (s.g[0], s.g[1] + s.q), (s.g[0], s.g[1] ^ 1)]
    show = lambda s, P: f"{P[0]} {P[1]}" if P else "b"
    public = lambda s, d: mul(s.E, d, s.g)
    partial = lambda s, P: P and max(P) < s.q and on(s.E, P)
    valid = lambda s, P: s.partial(P) and not mul(s.E, s.n, P)
    out = lambda s, P: P and string(P[0], s.q)
    dh = lambda s, d, P: s.out(mul(s.E, s.h * d, P))
    avf = lambda s, P: P[0] % 2 ** -(-clog2(s.n) // 2) + 2 ** -(-clog2(s.n) // 2)
    mqv = lambda s, d, Q, e, R, S: s.out(mul(s.E, s.h * ((e + s.avf(R) * d) % s.n), add(s.E, S, mul(s.E, s.avf(S), Q))))

class Safe(FFC):
    """MODP-2048, where -1 has order 2."""
    def __init__(s):
        s.p, s.n, s.g, s.head, s.show = SAFE[0], SAFE[0] // 2, 2, "b 0", str
        s.all = [s.p - 1, s.p - s.public(rng.randrange(1, s.n))]

class K233(ECC):
    """K-233, where (0, 1) has order 2."""
    def __init__(s):
        s.E, s.q, s.h, s.n = ((233, 2**74 + 1), 0, 1), 2**233, 4, 0x8000000000000000000000000000069d5bb915bcd46efb1ad5f173abdf
        s.g = (0x17232ba853a7e731af129f22ff4149563a419c26bf50a4c9d6eefad6126,
               0x1db537dece819b7f70f555a67c427a8cd9bf18aeb9b56e0c11056fae6a3)
        s.head = f"{name(s.E[0])} 0 1 {s.show(s.g)} {s.n} 4"
        s.all = [(0, 1), add(s.E, (0, 1), s.public(rng.randrange(1, s.n)))]

def schemes(G, m=0):
    """With m = 1 the ephemeral keys, which lie outside the subgroup, are validated partially."""
    a, b, e, f = (rng.randrange(1, G.n) for _ in range(4))
    A, B, E = map(G.public, (a, b, e))
    both = lambda *z: None if None in z else b"".join(z)
    own, other, pair, nonce = f"{a} {G.show(A)}", G.show(B), f"{e} {G.show(E)}", rng.randbytes(3)
    def line(i, role, keys, Z, N=b""):
        key = Z and ConcatKDFHash(hashes.SHA256(), 9, b"\1" + N + b"\2").derive(Z)
        print(f"{G.names[i]}{role} {G.head} {keys} 2 72 x01 x02 2 0 0 => {x(key)}")
    for F in G.all if m else (G.public(f), rng.choice(G.all), "fail"):
        ok, got = F != "fail" and (G.partial if m else G.valid)(F), F if F == "fail" else G.show(F)
        line(0, "", f"{m} {own} {other} {pair} {got}", both(G.dh(e, F), G.dh(a, B)) if ok else None)
        line(1, "", f"{m} {own} {other} {pair} {got}", G.mqv(a, B, e, E, F) if ok else None)
        line(2, "", f"{m} {pair} {got}", G.dh(e, F) if ok else None)
        line(3, "-V", f"{m} {own} {other} {got}", both(G.dh(a, F), G.dh(a, B)) if ok else None)
        line(4, "-V", f"{m} {own} {other} {got}", G.mqv(a, B, a, A, F) if ok else None)
        line(5, "-V", f"{m} {own} {got}", G.dh(a, F) if ok else None)
    if m:
        return
    line(3, "-U", f"{own} {other} {pair}", both(G.dh(e, B), G.dh(a, B)))
    line(4, "-U", f"{own} {other} {pair}", G.mqv(a, B, e, E, B))
    line(5, "-U", f"{other} {pair}", G.dh(e, B))
    line(6, "-U", f"{own} {other} {x(nonce)}", G.dh(a, B), nonce)
    line(6, "-V", f"{own} {other} {x(nonce)}", G.dh(a, B), nonce)
    line(6, "-V", f"{own} {other} fail", None)
    pre = "ffc-" * (type(G) is FFC)
    for P in rng.sample(list(G.all), 4) + list(G.all[:3]) + list(G.all[-5:]):
        print(f"{pre}validate {G.head} 0 {G.show(P)} =>", G.show(P) if G.valid(P) else "fail")
        print(f"{pre}consistent {G.head} {a} {G.show(P)} => {int(P == A)}")
        if pre and P < G.p:
            print(f"ffc-DH {G.head} {a} {P} => {x(G.dh(a, P))}\nffc-EphemPubKey {G.head} {P} => {x(string(P, G.p))}")
            print(f"ffc-MQV {G.head} {a} {P} {e} {B} {-P % G.p} => {x(G.mqv(a, P, e, B, -P % G.p))}")
        elif not pre:
            print(f"partial {G.head} {G.show(P)} =>", G.show(P) if G.partial(P) else "fail")
            if G.partial(P):
                print(f"CDH {G.head} {a} {G.show(P)} => {x(G.dh(a, P))}\navf {G.head} {G.show(P)} => {G.avf(P)}")
                print(f"MQV {G.head} {a} {G.show(P)} {e} {other} {G.show(P)} => {x(G.mqv(a, P, e, B, P))}")
                print(f"EphemPubKey {G.head} {G.show(P)} => {x(bytes(P))}")
    for d in 0, 1, G.n - 1, G.n:
        print(f"ffc-private {G.head} 99 {d} => {int(0 < d < G.n)} {int(0 < d < G.n)}" if pre else
              f"private {G.head} {d} => {int(0 < d < G.n)}")
    if pre:
        N, d = rng.randrange(clog2(G.n) - 1), rng.randrange(G.n)
        print(f"ffc-private {G.head} {N} {d} => {int(d > 0)} {int(0 < d < 2**N)}\nffc-private {G.head} {N} {2**N} => 1 0")

def conversions():
    n, v = rng.randrange(6), rng.getrandbits(rng.randrange(40))
    s = some(rng.randrange(20))
    print(f"len {v} => {(v + 1).bit_length()}\nT {n * 3} b{s} => b{s[:n * 3]}\nC4 b{s} => {int('0' + s, 2)}")
    print(f"C1 {v} {n} =>", x(v.to_bytes(n, "big")) if v < 256**n else "fail")
    print(f"C1 {256**n} {n} => fail\nC1 {256**n - 1} {n} => x{'ff' * n}")
    K = rng.choice([(251,), (257,), (65521,), (65537,), (3, 3), (7, 3), (9, 3), (13, 27), (17, 9)])
    a = rng.choice([rng.randrange(size(K)), size(K) - 1])
    print(f"C2 {name(K)} {a} => {x(string(a, size(K)))} {a}\nFR {name(K)} =>", size(K) + K[1] if K[1:] else "fail")

def formats():
    def item(fixed):
        if fixed and rng.randrange(2):
            s = some(rng.randrange(4))
            return "b" + s, s
        w, data = rng.randrange(1, 5), rng.randbytes(rng.randrange(5))
        return f"{w} {x(data)}", f"{len(data):0{w}b}" + bits(data) if len(data) < 2**w else None
    fields = [[item(i < 3) for _ in range(rng.randrange(4))] for i in range(5)]
    args = lambda fs: " ".join(" ".join([str(len(f)), *(a for a, _ in f)]) for f in fs)
    good = lambda fs: all(s is not None for f in fs for _, s in f)
    value = lambda fs: "b" + "".join(s for f in fs for _, s in f) if good(fs) and all(any(s for _, s in f) for f in fs[:3]) else "fail"
    print(f"FixedInfo {args(fields)} => {value(fields)}")
    if good(fields[:3]):
        print(f"FixedInfo-required {args(fields[:3])} => {value(fields[:3])}")
    pool = ["b1", "b0", "b10", "2 x01", "3 x01", "2 x02"]
    U, V, ids, *nonces = ([rng.choice(pool) for _ in range(n)] for n in (3, 3, 2, rng.randrange(2), rng.randrange(2)))
    print("includes", *(f"{len(l)} {' '.join(l)}".strip() for l in (U, V, ids, *nonces)), "=>",
          int({ids[0], *nonces[0]} <= set(U) and {ids[1], *nonces[1]} <= set(V)))
    parts = [rng.choice([DerInteger(rng.getrandbits(30)), DerOctetString(rng.randbytes(50))]).encode() for _ in range(5)]
    parts[3:] = (rng.choice([None, p]) for p in parts[3:])
    print("ASN1", *map(x, parts), "=>", x(DerSequence([p for p in parts if p]).encode()))

def confirmation(turn):
    data, rest = rng.randbytes(rng.randrange(99)), some(rng.randrange(20))
    def lines(row, key, whole, n):
        tag = "x" + octets(bits(whole)[:n]).hex() if 64 <= n <= 8 * len(whole) else "fail"
        head = f"confirm b{bits(key)}{rest}"
        print(f"{head} 2 {row} {n} 17 {x(data)} => {tag}")
        if tag != "fail":
            good = bits(whole)[:n]
            for given in good, good[:-1], good + "0", good[:-1] + "10"[int(good[-1])]:
                print(f"{head} 3 {row} {n} 17 {x(data)} b{given} =>", x(octets(rest)) if given == good else "fail")
    for i, h in [*enumerate(HASHES)][turn % 4::4]:
        key = rng.randbytes(rng.choice([14, 64, rng.randrange(65)]))
        tag = mac("HMAC-" + h, key, data)
        lines(f"{i} {8 * len(key)}", key, tag, rng.choice([63, 64, 8 * len(tag), 8 * len(tag) + 1, rng.randrange(64, 160)]))
    for i, K in enumerate((KMAC128, KMAC256)):
        key, n, S = rng.randbytes(rng.randrange(32, 65)), rng.randrange(8, 70), rng.randbytes(rng.randrange(4))
        tag = K.new(key=key, data=data, mac_len=n, custom=S).digest()
        lines(f"{11 + i} {8 * len(key)} {8 * n} {x(S)}", key, tag, rng.randrange(60, 8 * n + 2))
    for i in range(3):
        key = rng.randbytes(16 + 8 * i)
        lines(13 + i, key, mac("CMAC", key, data), rng.choice([64, 128, 129, rng.randrange(64, 128)]))
    U, V, a, b, t = some(rng.randrange(9)), some(rng.randrange(9)), *(rng.randbytes(rng.randrange(1, 4)) for _ in range(3))
    for i in range(17):
        kind = "1U 1V 2U 2V 1U 1v 2U 2V 1v 1U 1v 2U 2V 1U 1V 2U 2V".split()[i]
        body = U + V + bits(a + b) if kind[1] == "U" or i > 12 else V + U + bits(b * (kind[1] == "V") + a)
        print(f"MacData {i} b{U} b{V} {x(a)} {x(b)} {x(t)} =>",
              x(octets(bits(f"KC_{kind[0]}_{kind[1].upper()}".encode()) + body + bits(t))))

def derive(p, a, y):
    """The shared secret by the openssl command."""
    algorithm = DerSequence([DerObjectId("1.2.840.113549.1.3.1"), DerSequence([p, 2])])
    with tempfile.NamedTemporaryFile() as own, tempfile.NamedTemporaryFile() as peer:
        own.write(DerSequence([0, algorithm, DerOctetString(DerInteger(a).encode())]).encode()), own.flush()
        peer.write(DerSequence([algorithm, DerBitString(DerInteger(y).encode())]).encode()), peer.flush()
        return subprocess.run(["openssl", "pkeyutl", "-derive", "-inkey", own.name, "-peerkey", peer.name, "-peerform", "DER",
                               "-pkeyopt", "pad:1"], capture_output=True, check=True).stdout

def generation(turn):
    i = turn % 4
    p, s, D = SAFE[i], [112, 128][i % 2], f"b {[0, 1, 5, 6][i]}"
    q = p // 2
    if turn % 3 == 0:  # only the lengths make the parameters conform to Table 1
        p, q, s = 2**2047 + rng.getrandbits(2047), 2 ** (l := rng.choice([223, 255])) + rng.getrandbits(l), 112
        D = f"{p} {q} 2"
    N = rng.choice([2 * s, q.bit_length(), rng.randrange(2 * s, q.bit_length() + 1)])
    M = min(2**N, q)
    c = rng.choice([rng.getrandbits(N + 64), M - 2, M - 1, 2 ** (N + 64) - 1])
    pair = lambda k: f"{k} {pow(2, k, p)}"
    print(f"ffc-extra {D} {N} {s} {draws(N + 64, c)} => {pair(c % (M - 1) + 1)}\nffc-extra {D} {N} {s} fail => fail")
    c = rng.choice([0, M - 2, rng.randrange(M - 1)])
    for strings in (c, 5), (2**N - 1, M - 1, c, 5):
        print(f"ffc-testing {D} {N} {s} {draws(N, *strings)} fail => {pair(c + 1)}")
    print(f"ffc-testing {D} {N} {s} {draws(N, M - 1)} fail {draws(N, 5)} => fail")
    safe, l = D[0] == "b", q.bit_length()
    for N, t in (2 * s - 1, s), (2 * s, s), (l, s), (l + 1, s), (l, s - 1), (l, s + 1):
        ok = t == s and 2 * s <= N <= l
        print(f"ffc-inputs {D} {N} {t} => {int(safe and ok)} {int(not safe and ok and N == l)}")
        for op, bits in ("extra", draws(N + 64, 0)), ("testing", draws(N, 0) + " fail"):
            print(f"ffc-{op} {D} {N} {t} {bits} => {pair(1) if ok else 'fail'}")
    if safe:
        a, y = rng.getrandbits(256), rng.randrange(2, p - 1) ** 2 % p
        head, tail = f"ffc-dhEphem {D} 1 {a} 2", f"0 {p.bit_length()} 0 =>"
        print(f"{head} {y} {tail} {x(derive(p, a, y))}\n{head} {p - y} {tail} {x(string(pow(-y, a, p), p))}")
        for y in 0, 1, 2, p - 4, p - 2, p - 1, p, p + 2:
            print(f"ffc-validate {D} 1 {y} =>", y if 1 < y < p - 1 else "fail", f"\nffc-validate {D} 0 {y} =>", y if y == 2 else "fail")

def on_curves(turn):
    c, C, s = [("P-224", ec.SECP224R1(), 112), ("P-256", ec.SECP256R1(), 128), ("P-384", ec.SECP384R1(), 192),
               ("P-521", ec.SECP521R1(), 256)][turn % 4]
    n, point = C.group_order, lambda k: "{0.x} {0.y}".format(k.public_key().public_numbers())
    pair = lambda d: f"{d} {point(ec.derive_private_key(d, C))}"
    L, v = n.bit_length(), rng.choice([n - 2, rng.randrange(n - 1)])
    print(f"testing-{c} {s} {draws(L, 0, 5)} fail => {pair(1)}\ntesting-{c} {s} {draws(L, n - 1)} fail {draws(L, 5)} => fail")
    print(f"testing-{c} {s} {draws(L, 2**L - 1, n - 1, v, 5)} fail => {pair(v + 1)}")
    v = rng.choice([n - 2, n - 1, 2 ** (L + 64) - 1, rng.getrandbits(L + 64)])
    print(f"extra-{c} {s} {draws(L + 64, v)} => {pair(v % (n - 1) + 1)}\nextra-{c} {s} fail => fail")
    for t in s - 1, s + 1:
        print(f"extra-{c} {t} {draws(L + 64, 0)} => fail\ntesting-{c} {t} {draws(L, 0)} => fail")
    a, b = (ec.derive_private_key(rng.randrange(1, n), C) for _ in range(2))
    print(f"CDH-{c} {a.private_numbers().private_value} {point(b)} => {x(a.exchange(ec.ECDH(), b.public_key()))}")

for turn in range(int(sys.argv[2])):
    for _ in range(2):
        schemes(FFC()), schemes(ECC()), conversions(), formats()
    confirmation(turn), generation(turn)
    if turn < 8:
        on_curves(turn)
    if turn < 1:
        schemes(Safe(), 1), schemes(K233(), 1)
