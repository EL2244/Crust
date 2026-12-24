#!/usr/bin/env python3
"""X690.py SEED COUNT: encodings from PyCryptodome, and named bits and refusals from the package cryptography."""
import random, sys
from Crypto.Util import asn1
from cryptography.hazmat.primitives.asymmetric.utils import decode_dss_signature
from cryptography.x509 import KeyUsage
rng = random.Random(int(sys.argv[1]))

def number():
    return rng.choice([0, 1, 127, 128, 255, 256, 2 ** 14 - 1, 2 ** 14, 2 ** 15, rng.getrandbits(rng.randrange(1, 99))])

def value(depth, **tag):
    """A value as the runner writes it, and its encoding with the given implicit tag."""
    kind = rng.randrange(-1, 10 if depth else 7)
    if kind == -1:
        t, x = rng.choice([12, *range(18, 29), 30]), rng.randbytes(rng.randrange(4))
        return f"{t} x{x.hex()}", asn1.DerObject(t, x, **tag).encode()
    if kind == 0:
        i = rng.choice([1, -1]) * number() - rng.randrange(2)
        return f"2 {i}", asn1.DerInteger(i, **tag).encode()
    if kind == 1:
        x = rng.randbytes(rng.randrange(4))
        return "3 b" + "".join(f"{c:08b}" for c in x), asn1.DerBitString(x, **tag).encode()
    if kind == 2:
        x = rng.randbytes(rng.choice([0, 1, 127, 128, 255, 256, rng.randrange(300)]))
        return "4 x" + x.hex(), asn1.DerOctetString(x, **tag).encode()
    if kind == 3:
        return "5", asn1.DerObject(5, b"", **tag).encode()
    if kind == 4:
        arcs = [rng.randrange(3), rng.choice([0, 39, rng.randrange(40)])] + [number() for _ in range(rng.randrange(4))]
        return f"6 {len(arcs)} {' '.join(map(str, arcs))}", asn1.DerObjectId(".".join(map(str, arcs)), **tag).encode()
    if kind == 5:
        b = rng.randrange(2)
        return f"1 {b}", asn1.DerBoolean(bool(b), **tag).encode()
    n = number_of_tag()
    if kind == 6:
        x = rng.randbytes(rng.randrange(4))
        return f"{128 + n} x{x.hex()}", asn1.DerOctetString(x, **(tag or {"implicit": n})).encode()
    items = [value(depth - 1) for _ in range(rng.randrange(4))]
    if kind == 9:
        return " ".join([f"49 {len(items)}"] + [s for s, _ in items]), \
            asn1.DerObject(17, b"".join(x for _, x in items), constructed=True, **tag).encode()
    head, tag = (48, tag) if kind == 7 else (160 + n, tag or {"implicit": n})
    text = " ".join([f"{head} {len(items)}"] + [s for s, _ in items])
    return text, asn1.DerSequence([x for _, x in items], **tag).encode()

def number_of_tag():
    return rng.choice([0, 30, rng.randrange(31)])

def pair(x):
    try:
        return "%d %d" % decode_dss_signature(x)
    except ValueError:
        return "fail"

for _ in range(10 * int(sys.argv[2])):
    (s, x), (t, y), (u, z) = value(3), value(1), value(1)
    print(f"der-encode {s} => x{x.hex()}\nder-decode x{x.hex()} => {s}")
    print(f"der-equal {s} {s} => 1\nder-equal 48 2 {s} {t} 48 2 {s} {u} => {int(y == z)}")
    a, b = (bytes(rng.choices([0, 1, 128], k=rng.randrange(4))) for _ in "ab")
    print(f"der-greater x{a.hex()} x{b.hex()} => {int(a > b)}")
    items = list({rng.choice([1, -1]) * number() for _ in range(rng.randrange(1, 5))})
    sorted_ = asn1.DerSetOf(items).encode()
    given = asn1.DerObject(17, b"".join(asn1.DerInteger(i).encode() for i in items), constructed=True).encode()
    print(f"der-set-of x{given.hex()} =>", " ".join(f"2 {i}" for i in items) if given == sorted_ else "fail")
    bits = [rng.random() < 0.4 for _ in range(9)]
    bits[4] = bits[4] or bits[7] or bits[8]
    named = "b" + "".join(str(int(b)) for b in bits), KeyUsage(*bits).public_bytes().hex()
    print("der-named {0} => x{1}\nder-named 9 x{1} => {0}".format(*named))
    n = number_of_tag()
    s, x = value(2, implicit=n)
    print(f"der-implicit {n} {s} => x{x.hex()}\nder-retag {s.split()[0]} x{x.hex()} => {s}")
    i = rng.randrange(-999, 999)
    print(f"der-encode {160 + n} 1 2 {i} => x{asn1.DerInteger(i, explicit=n).encode().hex()}")
    x = bytearray(asn1.DerSequence([number(), rng.choice([number(), rng.getrandbits(1100)])]).encode())
    print(f"der-pair x{x.hex()} => {pair(bytes(x))}")
    i = rng.randrange(min(len(x), 9))
    x[i:i + rng.randrange(2)] = rng.choice([b"", b"\0", b"\x80", b"\x81", b"\xff", rng.randbytes(1)])
    print(f"der-pair x{x.hex()} => {pair(bytes(x))}")
    if x[1] < 128:
        x[1] = len(x) - 2
        print(f"der-pair x{x.hex()} => {pair(bytes(x))}")
