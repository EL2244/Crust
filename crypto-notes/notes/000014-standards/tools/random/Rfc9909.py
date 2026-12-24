#!/usr/bin/env python3
"""Rfc9909.py SEED COUNT: random keys in their formats, encoded by PyCryptodome."""
import random, sys
from Crypto.Util import asn1
rng = random.Random(int(sys.argv[1]))

for _ in range(int(sys.argv[2])):
    arc = rng.choice([*range(20, 32), *range(35, 47)])
    n, oid = 16 + 8 * ((arc - 20) % 15 % 6 // 2), asn1.DerObjectId(f"2.16.840.1.101.3.4.3.{arc}")
    parts, a = [rng.randbytes(n) for _ in range(4)], asn1.DerSequence([oid])
    pk = parts[2] + parts[3]
    print(f"public x{asn1.DerSequence([a, asn1.DerBitString(pk)]).encode().hex()} => x{oid.encode().hex()} x{pk.hex()} 1")
    key = asn1.DerSequence([1, a, asn1.DerOctetString(b"".join(parts)), asn1.DerBitString(pk, implicit=1)]).encode().hex()
    print(f"elements x{key} =>", *("x" + x.hex() for x in parts))
    print(f"private x{key} => x{oid.encode().hex()} {4 * n} 0 x{pk.hex()} 1")
