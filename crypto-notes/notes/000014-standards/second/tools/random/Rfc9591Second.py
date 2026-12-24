#!/usr/bin/env python3
"""Rfc9591Second.py SEED COUNT: runs of the protocol in which every discrete logarithm is known, so that only multiples
of the generator are needed. They come from pycryptodome and cryptography, which also verifies the EdDSA signatures.
The generator is Python's Mersenne Twister."""
import hashlib, random, sys
from Crypto.PublicKey import ECC
from cryptography.hazmat.primitives.asymmetric import ec, ed448, ed25519
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
show = lambda *v: " ".join(show(*a) if isinstance(a, (list, tuple)) else x(a) if isinstance(a, bytes) else str(a) for a in v)
PARAMETERS, PARTICIPANT, IDENTITY, MALFORMED, TOO_LONG, RANDOMNESS, UNSORTED, UNCOMMITTED, SIGNATURE = (
    f"fail {i}" for i in range(9))

def edwards(curve, n):
    G = ECC.construct(curve=curve, seed=bytes(n))._curve.G
    encode = lambda P: (int(P.y) + (int(P.x) % 2 << 8 * n - 1)).to_bytes(n, "little")
    return G, encode

def ristretto(P, p=2**255 - 19):
    """The encoding s of a point (x, y) of the coset has s^2 = (1 - y) / (1 + y), for x y nonnegative and y nonzero,
    and with the sign of x and y chosen so that x is nonnegative."""
    i, (a, b) = pow(2, (p - 1) // 4, p), (int(P.x), int(P.y))
    if a * b % p % 2 or b == 0:
        a, b = i * b % p, i * a % p
    if a % 2:
        b = p - b
    u = (1 - b) * pow(1 + b, -1, p) % p
    s = pow(u, (p + 3) // 8, p)
    s = s if s * s % p == u else s * i % p
    assert s * s % p == u
    return (p - s if s % 2 else s).to_bytes(32, "little")

def xmd(m, dst):
    h, dst = lambda s: hashlib.sha256(s).digest(), dst + bytes([len(dst)])
    b0 = h(bytes(64) + m + b"\0\x30\0" + dst)
    b1 = h(b0 + b"\1" + dst)
    return (b1 + h(bytes(a ^ b for a, b in zip(b0, b1)) + b"\2" + dst))[:48]

class Suite:
    def __init__(S, s, p, Ne, Ns, endian, context, H, base):
        S.s, S.p, S.Ne, S.Ns, S.endian, S.context, S.H, S.multiple = s, p, Ne, Ns, endian, context, H, base
    def base(S, k):
        return S.multiple(k % S.p) if k % S.p else 0
    def ser(S, k):
        return k.to_bytes(S.Ns, S.endian)
    def scalar(S, label, m):
        if S.endian == "big":
            return int.from_bytes(xmd(m, S.context + label)) % S.p
        prefix = {(1, b"chal"): b"", (3, b"chal"): b"SigEd448\0\0"}.get((S.s, label), S.context + label)
        return int.from_bytes(S.H(prefix + m), "little") % S.p

(G25519, e25519), (G448, e448) = edwards("ed25519", 32), edwards("ed448", 57)
compressed = lambda curve: lambda k: ec.derive_private_key(k, curve).public_key().public_bytes(
    Encoding.X962, PublicFormat.CompressedPoint)
sha512, sha256 = lambda m: hashlib.sha512(m).digest(), lambda m: hashlib.sha256(m).digest()
l, l448 = int(G25519._curve.order), int(G448._curve.order)
suites = [Suite(1, l, 32, 32, "little", b"FROST-ED25519-SHA512-v1", sha512, lambda k: e25519(G25519 * k)),
          Suite(2, l, 32, 32, "little", b"FROST-RISTRETTO255-SHA512-v1", sha512, lambda k: ristretto(G25519 * k)),
          Suite(3, l448, 57, 57, "little", b"FROST-ED448-SHAKE256-v1", lambda m: hashlib.shake_256(m).digest(114),
                lambda k: e448(G448 * k)),
          Suite(4, ec.SECP256R1().group_order, 33, 32, "big", b"FROST-P256-SHA256-v1", sha256, compressed(ec.SECP256R1())),
          Suite(5, ec.SECP256K1().group_order, 33, 32, "big", b"FROST-secp256k1-SHA256-v1", sha256, compressed(ec.SECP256K1()))]

def lagrange(p, L, i):
    num = den = 1
    for j in L:
        if j != i:
            num, den = num * j, den * (j - i)
    return num * pow(den, -1, p) % p

def edges(S):
    s, p, B = S.s, S.p, S.base(1)
    identity = {1: (1).to_bytes(32, "little"), 2: bytes(32), 3: (1).to_bytes(57, "little")}.get(s, b"\0")
    for buf in identity, bytes(S.Ne), b"\xff" * S.Ne, B[:-1], B + b"\0", b"":
        print(show("deserializeElement", s, buf, "=>", MALFORMED))
    for k in p - 1, p, 256**S.Ns - 1:
        print(show("deserializeScalar", s, S.ser(k), "=>", k if k < p else MALFORMED))
    for buf in bytes(S.Ns - 1), bytes(S.Ns + 1):
        print(show("deserializeScalar", s, buf, "=>", MALFORMED))
    print(show("serializeElement", s, 0, "=>", IDENTITY), show("sum", s, "=> 0 b1"), show("base", s, 0, "=> 0"), sep="\n")
    print(show("same", s, 0, 0, "=> b1"), show("same", s, 0, B, "=> b0"), show("interpolate", s, "=> 0"), sep="\n")
    for op, out in ("encode", "x"), ("factors", ""), ("aggregate", "0 0"), ("publish", IDENTITY):
        print(show(op, s, B, b"", 0, "=>", out))
    for op in "transcript", "factors", "aggregate":
        print(show(op, s, 0, b"", 0, "=>", IDENTITY), show(op, s, B, b"", 1, 1, B, 0, "=>", IDENTITY), sep="\n")
    print(show("schnorrSign", s, b"", 0, 1, "=>", IDENTITY), show("schnorrSign", s, b"", 1, 0, "=>", IDENTITY), sep="\n")
    print(show("schnorrSign", s, b"", 1, "fail =>", RANDOMNESS), show("schnorrVerify", s, b"", 0, 0, B, "=>", IDENTITY), sep="\n")
    for b in range(p.bit_length() - 2, p.bit_length() + 2):
        print(show("close", s, b, 2**b - 1, "=>", f"b{int((p - 2**b)**2 < 2**b)}", (2**b - 1) % p))
    print(show("wide", s, "fail => fail fail"), show("sampled", s, 0, "fail => b1"), sep="\n")
    for ids, ok in ([1, 3], 1), ([1], 0), ([1, 1], 0), ([1, 4], 0), ([1, 2, 3], 1), ([1, 2, 3, 3], 0):
        print(show("admits", s, 2, 3, ids, f"=> b{ok}"))

def torsion(S, G, encode, T):
    """A point of small order is refused in an element and ignored in a signature."""
    a, r, m = rng.randrange(1, S.p), rng.randrange(1, S.p), rng.randbytes(5)
    for A, R in (G * a + T, G * r), (G * a, G * r + T), (G * a, T), (T, G * r), (G * a, T + (-T)):
        c = S.scalar(b"chal", encode(R) + encode(A) + m)
        z = ((r if R != T and R != T + (-T) else 0) + c * (a if A != T else 0)) % S.p
        print(show("verify", S.s, encode(A), m, encode(R) + S.ser(z), "=> b1"))
        print(show("verify", S.s, encode(A), m, encode(R) + S.ser((z + 1) % S.p), "=> b0"))
    print(show("deserializeElement", S.s, encode(G * a + T), "=>", MALFORMED))

def run(S):
    s, p, scalar = S.s, S.p, lambda: rng.randrange(1, S.p)
    a, b, m = scalar(), scalar(), rng.randbytes(rng.choice([0, 1, 100]))
    print(show("sum", s, a, S.base(b), b, S.base(1), "=>", S.base(a * b + b), "b0"))
    print(show("sum", s, a, S.base(b), p - b, S.base(a), "=> 0 b1"), show("deserializeElement", s, S.base(a), "=>", S.base(a)), sep="\n")
    print(show("hash", s, m, "=>", [S.scalar(u, m) for u in (b"rho", b"chal", b"nonce")],
               [S.H(S.context + u + m) for u in (b"msg", b"com", b"Quux-pre-hash")]))
    c = S.scalar(b"chal", S.base(b) + S.base(a) + m)
    print(show("challenge", s, S.base(b), S.base(a), m, "=>", c), show("schnorrSign", s, m, a, b, "=>", S.base(b), (b + c * a) % p), sep="\n")
    for z, ok in ((b + c * a) % p, 1), (a, 0):
        print(show("schnorrVerify", s, m, S.base(b), z, S.base(a), f"=> b{ok}"))
        print(show("encodeSignature", s, S.base(b), z, "=>", S.base(b) + S.ser(z)))
    wide = rng.randbytes(-(-3 * (p - 1).bit_length() // 16))
    print(show("wide", s, wide, "=>", [int.from_bytes(wide, e) % p for e in ("little", "big")]))
    draws = [S.ser(p), S.ser(256**S.Ns - 1), S.ser(a), S.ser(b)]
    for k, out, ok in (2, a, 1), (2, b, 0), (3, b, 0), (1, "fail", 0), (4, "fail", 0):
        print(show("sampled", s, k, out, draws, f"=> b{ok}"))
    print(show("sampled", s, 2, "fail", draws[:2], "=> b1"))
    # Key generation
    t = rng.randrange(1, 4)
    n = rng.randrange(t, 5)
    f = [scalar()] + [rng.choice([0, scalar(), scalar()]) for _ in range(t - 1)]
    share = {i: sum(c * i**j for j, c in enumerate(f)) % p for i in range(1, n + 1)}
    A, PK = [S.base(c) for c in f], S.base(f[0])
    print(show("deal", s, t, n, f, "=>", list(share.items()), PK, A))
    if t > 1:
        print(show("deal", s, t, n, f[:-1], "fail =>", RANDOMNESS))
    print(show("groupInfo", s, t, n, A, "=>", PK, [S.base(k) for k in share.values()]))
    ids = sorted(rng.sample(list(share), rng.randrange(t, n + 1)))
    points, me = [(i, share[i]) for i in rng.sample(ids, len(ids))], rng.choice(ids)
    print(show("vssVerify", s, t, n, me, share[me], A, "=> b1"), show("vssVerify", s, t, n, me, a, A, "=> b0"), sep="\n")
    print(show("combine", s, t, n, points, "=>", f[0]), show("combine", s, t, n, points[:t - 1], "=>", PARAMETERS), sep="\n")
    print(show("interpolate", s, points, points[:1], "=>", PARAMETERS), show("interpolate", s, points, 0, a, "=>", a), sep="\n")
    print(show("lagrange", s, me, ids, "=>", lagrange(p, ids, me)), show("lagrange", s, n + 1, ids, "=>", PARAMETERS), sep="\n")
    print(show("lagrange", s, me, ids, n + 1, n + 1, "=>", PARAMETERS))
    # Round one
    r = {i: (rng.randbytes(32), rng.randbytes(32)) for i in ids}
    nonce = {i: [S.scalar(b"nonce", u + S.ser(share[i])) for u in r[i]] for i in ids}
    comm = [(i, S.base(d), S.base(e)) for i, (d, e) in nonce.items()]
    mine = comm[ids.index(me)]
    print(show("commit", s, me, share[me], r[me], "=>", nonce[me], mine[1:]), show("nonce", s, share[me], r[me][0], "=>", nonce[me][0]), sep="\n")
    print(show("commit", s, me, share[me], r[me][0], "fail =>", RANDOMNESS))
    wire = [(S.ser(i), D, E) for i, D, E in comm]
    print(show("receive", s, wire, "=>", comm), show("receive", s, wire, wire[-1], "=>", comm, comm[-1]), sep="\n")
    print(show("receive", s, S.ser(n + 1), PK, PK, wire, "=>", UNSORTED))
    for bad in (S.ser(0), PK, PK), (S.ser(p), PK, PK), (S.ser(n), bytes(S.Ne), PK), (S.ser(n), PK, bytes(S.Ne)):
        print(show("receive", s, wire, bad, "=>", MALFORMED))
    # Round two
    session = [s, PK, m, len(ids), comm]
    encoded = b"".join(b"".join(c) for c in wire)
    prefix = PK + S.H(S.context + b"msg" + m) + S.H(S.context + b"com" + encoded)
    rho = {i: S.scalar(b"rho", prefix + S.ser(i)) for i in ids}
    R = S.base(sum(d + rho[i] * e for i, (d, e) in nonce.items()))
    c = S.scalar(b"chal", R + PK + m)
    z = {i: (d + e * rho[i] + lagrange(p, ids, i) * share[i] * c) % p for i, (d, e) in nonce.items()}
    sig = R + S.ser(sum(z.values()) % p)
    print(show("encode", session, "=>", encoded, ids), show("factors", session, "=>", list(rho.items())), sep="\n")
    print(show("factor", session, me, "=>", rho[me]), show("factor", session, n + 1, "=>", PARTICIPANT), sep="\n")
    print(show("weight", session, me, "=>", c * lagrange(p, ids, me) % p))
    print(show("factorIn", s, me, list(rho.items()), me, a, "=>", rho[me]), show("factorIn", s, n + 1, list(rho.items()), "=>", PARTICIPANT), sep="\n")
    print(show("groupCommitment", s, len(ids), comm, list(rho.items())[::-1], "=>", R))
    print(show("groupCommitment", s, len(ids), comm, list(rho.items())[1:], "=>", PARTICIPANT))
    print(show("sign", session, me, share[me], nonce[me], "=>", z[me]), show("sign", session, n + 1, a, a, a, "=>", PARTICIPANT), sep="\n")
    print(show("sign", s, PK, m, len(ids) + 1, comm, comm[-1], me, share[me], nonce[me], "=>", PARAMETERS))
    print(show("respond", session, me, share[me], nonce[me], "=>", S.ser(z[me]), "b0"))
    for i, held in (me, []), (me, [a, nonce[me][1]]), (me, [nonce[me][0], a]), (n + 1, nonce[me]):
        print(show("respond", session, i, share[me], held, "=>", UNCOMMITTED))
    print(show("verifyShare", session, mine, S.base(share[me]), z[me], "=> b1"))
    for wrong in (mine, S.base(a), z[me]), (mine, S.base(share[me]), a), ((me, mine[2], mine[1]), S.base(share[me]), z[me]):
        print(show("verifyShare", session, wrong, "=> b0"))
    print(show("verifyShare", session, n + 1, mine[1:], PK, a, "=>", PARTICIPANT))
    print(show("culprits", session, [(S.base(share[i]), a if i == me else z[i]) for i in ids], "=>", me))
    print(show("aggregate", session, list(z.values()), "=>", R, sum(z.values()) % p))
    print(show("publish", session, [S.ser(k) for k in z.values()], "=>", sig))
    print(show("publish", session, [S.ser(k) for k in z.values()][1:], "=>", SIGNATURE))
    print(show("publish", session, S.ser(p), "=>", MALFORMED))
    print(show("verify", s, PK, m, sig, "=> b1"), show("verify", s, PK, m + b"\0", sig, "=> b0"), sep="\n")
    print(show("verify", s, PK, m, R + S.ser(p), "=> b0"), show("verify", s, b"\xff" * S.Ne, m, sig, "=> b0"), sep="\n")
    if s in (1, 3):
        (ed25519.Ed25519PublicKey if s == 1 else ed448.Ed448PublicKey).from_public_bytes(PK).verify(sig, m)

eight = ECC.EccPoint(14399317868200118260347934320527232580618823971194345261214217575416788799818,
                     55188659117513257062467267217118295137698188065244968500265048394206261417927, "ed25519")
for S in suites:
    edges(S)
for j in range(1, 8):
    torsion(suites[0], G25519, e25519, eight * j)
for j in range(1, 4):
    torsion(suites[2], G448, e448, ECC.EccPoint(1, 0, "ed448") * j)
for i in range(max(5, int(sys.argv[2]) // 2)):
    run(suites[i % 5])
