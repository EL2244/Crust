#!/usr/bin/env python3
"""Sp80038gSecond.py SEED COUNT: the component functions on random inputs, from Python's integers and from CBC in
the package cryptography."""
import random, sys
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
rng = random.Random(int(sys.argv[1]))
out = lambda *words: print("second." + " ".join(map(str, words)))
x = lambda s: "x" + s.hex()

for _ in range(int(sys.argv[2])):
    radix, m = rng.randrange(2, 37), rng.randrange(1, 40)
    digits = [rng.randrange(radix) for _ in range(m)]
    number = int("".join("0123456789abcdefghijklmnopqrstuvwxyz"[d] for d in digits), radix)
    out("NUMradix", radix, *digits, "=>", number)
    out("STR", radix, m, number, "=>", *digits)
    out("STR", radix, m, radix ** m, "=> fail")
    out("REV", radix, *digits, "=>", *digits[::-1])
    s = rng.randbytes(m)
    out("NUM", x(s), "=>", int.from_bytes(s))
    out("bytes", m, int.from_bytes(s), "=>", x(s))
    out("REVB", x(s), "=>", x(s[::-1]))
    key, blocks = rng.randbytes(rng.choice([16, 24, 32])), [rng.randbytes(16) for _ in range(rng.randrange(1, 6))]
    cbc = Cipher(algorithms.AES(key), modes.CBC(bytes(16))).encryptor().update(b"".join(blocks))
    out("PRF", x(key), *map(x, blocks), "=>", x(cbc[-16:]))
    radix = rng.choice([rng.randrange(2, 2**16 + 1), 2 ** rng.randrange(1, 17), rng.randrange(2, 300)])
    b = next(b for b in range(999) if radix ** m <= 256 ** b)
    out("b-d", radix, m, "=>", b, 4 * -(-b // 4) + 4)
    # The limits on the lengths, each from both sides.
    lo = next(n for n in range(2, 99) if radix ** n >= 100)
    top = 2 * (next(k for k in range(99) if radix ** k > 2 ** 96) - 1)
    for minlen in lo - 1, lo, lo + rng.randrange(20):
        for maxlen in minlen - 1, minlen, top - 1, top, top + 1, 2 ** 32 - 1, 2 ** 32:
            ok = radix ** minlen >= 100 and 2 <= minlen <= maxlen
            out("parameters", radix, minlen, maxlen, "=>",
                f"b{int(ok and maxlen < 2 ** 32)}{int(ok and maxlen <= top)}{int(ok and radix ** minlen >= 10 ** 6)}")
