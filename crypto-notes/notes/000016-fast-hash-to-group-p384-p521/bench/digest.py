"""digest.py 384|521: what bench.c has to compute, from the reference."""
import hashlib
import os
import sys

code = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../code")
sys.path.insert(0, code + "/reference")
import baselines
import curves
import maps

E = {"384": curves.P384, "521": curves.P521}[sys.argv[1]]
shake = lambda data, n: hashlib.shake_256(data).digest(n)
digest = lambda f: int.from_bytes(shake(b"".join(f(shake(bytes([i]), 4 * E.L)) for i in range(16)), 8), "little")
table, tag = maps.table(E), b"x" * 24
wide, H = baselines.SUITES[E.name]
total = digest(lambda data: table["derive_b"][1](data[:2 * E.L]))      # the public entry
for name, (n, f) in table.items():
    total += digest(lambda data: f(data[:n]))
    if n == 2 * wide:
        total += digest(lambda data: f(baselines.expand_message_xmd(H, data[:32], tag, n)))
    elif n == 2 * E.L and name != "derive_d":
        total += digest(lambda data: f(shake(tag + data[:32], n)))
print("%016x" % (total % 2**64))
