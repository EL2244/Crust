#!/usr/bin/env python3
"""Sp800108.py SEED COUNT: vectors on random inputs from the KBKDF of the openssl command and of the packages
cryptography and pycryptodome. What these lack is composed here from an outside MAC or from small functions."""
import hashlib, hmac, random, subprocess, sys
from Crypto.Hash import KMAC128, KMAC256
from Crypto.Protocol.KDF import SP800_108_Counter
from cryptography.hazmat.primitives import cmac, hashes
from cryptography.hazmat.primitives.ciphers.algorithms import AES
from cryptography.hazmat.primitives.kdf.kbkdf import KBKDFCMAC, KBKDFHMAC, CounterLocation, Mode

HASHES = {"SHA-1": "sha1", "SHA-224": "sha224", "SHA-256": "sha256", "SHA-512/224": "sha512_224",
          "SHA-512/256": "sha512_256", "SHA-384": "sha384", "SHA-512": "sha512", "SHA3-224": "sha3_224",
          "SHA3-256": "sha3_256", "SHA3-384": "sha3_384", "SHA3-512": "sha3_512"}
x = lambda s: "x" + s.hex()
bits = lambda s: "".join(f"{c:08b}" for c in s)
octets = lambda s: bytes(int(s[i:i + 8].ljust(8, "0"), 2) for i in range(0, len(s), 8))

def openssl(kdf, n, **values):
    options = [f"hex{k}:{v.hex()}" if type(v) is bytes else f"{k.replace('_', '-')}:{v}" for k, v in values.items() if v != b""]
    return subprocess.run(["openssl", "kdf", "-binary", "-keylen", str(n), *(a for o in options for a in ("-kdfopt", o)), kdf],
                          capture_output=True, check=True).stdout

def mac(name, key, message):
    if name.startswith("HMAC"):
        return hmac.digest(key, message, HASHES[name[5:]])
    c = cmac.CMAC(AES(key))
    c.update(message)
    return c.finalize()

def choice(name):
    return {"mac": "HMAC", "digest": HASHES[name[5:]].replace("_", "-")} if name.startswith("HMAC") else \
           {"mac": "CMAC", "cipher": f"AES-{name[8:]}-CBC"}

def derive(mode, prf, h, most, r, order, label, context, L2, L, iv):
    """The three modes on strings of 0 and 1, for a PRF that takes fewer than most bits."""
    fields = lambda v, i: "".join([v, i, label, "0" * 8, context, L2][f] for f in order)
    count = lambda i: format(i % 2 ** abs(r), f"0{abs(r)}b")[::-1 if r < 0 else 1] if r else ""
    n = -(-L // h)
    value = {"counter": 0, "feedback": max(h * (n > 1), len(iv)), "pipeline": h}[mode]
    if abs(r) > 32 or mode == "counter" and (not r or n >= 2 ** abs(r)) or value + abs(r) + len(fields("", "")) >= most:
        return "fail"
    result, K, A = "", iv * (mode == "feedback"), fields("", "")
    for i in range(1, n + 1):
        A = prf(A) if mode == "pipeline" else ""
        K = prf(fields({"counter": "", "feedback": K, "pipeline": A}[mode], count(i)))
        result += K
    return x(octets(result[:L]))

small = lambda n, s: format(int("1" + s, 2) % 1000003 % 2 ** n, f"0{n}b")

def hmac_small(key, text):
    k = int((small(8, key) if len(key) > 56 else key).ljust(56, "0"), 2)
    pad = lambda c: format(k ^ int.from_bytes(c * 7), "056b")
    return small(8, pad(b"\x3a") + small(8, pad(b"\x6c") + text))

def main(rng, count):
    some = lambda n: format(rng.getrandbits(n), f"0{n}b") if n else ""
    for turn in range(count):
        for name in [*("HMAC-" + h for h in HASHES), "CMAC-AES128", "CMAC-AES192", "CMAC-AES256"][turn % 5::5]:
            key = rng.randbytes(int(name[8:]) // 8 if "CMAC" in name else rng.randrange(1, 200))
            label, context = bytes(rng.randrange(1, 256) for _ in range(rng.randrange(1, 40))), rng.randbytes(rng.randrange(1, 40))
            prf, n = lambda m: mac(name, key, m), rng.randrange(1, 200)
            h, L2 = len(prf(b"")), (8 * n).to_bytes(4)
            args = f"{x(key)} {x(label)} {x(context)} {x(L2)} {8 * n}"
            outside = lambda **v: x(openssl("KBKDF", n, key=key, salt=label, **choice(name), **v))
            iv, l, s = rng.choice([b"", rng.randbytes(h)]), rng.randrange(2), rng.randrange(2)
            order, K0 = "x000102" + "03" * s + "04" + "05" * l, prf(label + b"\0" + context + L2)
            print(f"counter-{name} 32 0 {args} x => {outside(info=context)}")
            print(f"counter-{name} 32 {order} {args} x => {outside(info=context, use_l=l, use_separator=s)}")
            print(f"feedback-{name} 32 0 {args} {x(iv)} => {outside(info=context, mode='feedback', seed=iv)}")
            print(f"counter-guarded-{name} 32 0 {args} x => {outside(info=context + L2 + K0, use_l=0)}")
            print(f"feedback-guarded-{name} 32 0 {args} x => {outside(info=context, mode='feedback', seed=K0)}")
            print(f"counter-{name} 32 0 {args} x => {x(SP800_108_Counter(key, n, lambda _, m: prf(m), label=label, context=context))}"
                  * (0 not in context))
            r, t = rng.randrange(1, 5), rng.randrange(2, 5)
            for order, location in ("0", CounterLocation.BeforeFixed), ("x000203040501", CounterLocation.AfterFixed):
                f, a = (KBKDFCMAC, AES) if "CMAC" in name else (KBKDFHMAC, getattr(hashes, HASHES[name[5:]].upper())())
                out = f(a, Mode.CounterMode, n, r, t, location, label, context, None).derive(key)
                print(f"counter-{name} {8 * r} {order} {x(key)} {x(label)} {x(context)} {x(L2[-t:])} {8 * n} x => {x(out)}")
            r = rng.choice([0, 8 * r])
            out = derive("pipeline", lambda m: bits(prf(octets(m))), 8 * h, 2 ** 60, r, range(6), *map(bits, (label, context, L2)), 8 * n, "")
            print(f"pipeline-{name} {r} 0 {args} x => {out}")
        for name, f in ("KMAC128", KMAC128), ("KMAC256", KMAC256):
            key, context, label, n = rng.randbytes(rng.randrange(32, 200)), rng.randbytes(rng.randrange(99)), rng.randbytes(rng.randrange(999)), rng.randrange(8, 300)
            print(f"KDF-{name} {x(key)} {x(context)} {8 * n} {x(label)} => {x(f.new(key=key, data=context, mac_len=n, custom=label).digest())}")
            print(f"KDF-{name} {x(key)} {x(context)} {8 * n} => {x(f.new(key=key, data=context, mac_len=n).digest())}")
        # Every order, counters of every length, and the limits on lengths.
        for name, h, most, f in ("small", 3, 40, lambda k, m: small(3, k + m)), ("HMAC-small", 8, 72, hmac_small):
            for mode in "counter", "feedback", "pipeline":
                for edge in 0, 1, 5:
                    r = rng.choice([0, 1, -1, 2, -2, 3, 32, 33, rng.randrange(-12, 12)]) if name == "small" else rng.randrange(1, 33)
                    order = [0, 1, *rng.sample([2, 3, 4, 5], rng.randrange(5))]
                    rng.shuffle(order)
                    key, iv, data = some(rng.choice([0, 55, 56, 57, 127])), some(rng.randrange(2 * h)), [some(rng.randrange(4)) for _ in range(3)]
                    used = {"counter": 0, "feedback": rng.choice([h, len(iv)]), "pipeline": h}[mode] + abs(r) + 8 * (3 in order) + \
                        sum(len(d) for d, i in zip(data, (2, 4, 5)) if i in order)
                    data[1] += some(max(0, most - edge - used))
                    for L in 0, 1, h, h + 1, h * (2 ** min(abs(r), 4) - 1), h * (2 ** min(abs(r), 4) - 1) + 1, rng.randrange(600):
                        out = derive(mode, lambda m: f(key, m), h, most, r, order, *data, L, iv)
                        print(f"{mode}-{name} {r} {x(bytes(order))} b{key} b{' b'.join(data)} {L} b{iv} => {out}")
            for edge in 0, 1:
                key, r, L = some(9), rng.randrange(1, 9), rng.randrange(30)
                data = some(3), some(most - edge - h - r - 16), some(5)
                K0, args = f(key, data[0] + "0" * 8 + data[1] + data[2]), f"{r} 0 b{key} b{' b'.join(data)} {L} b"
                print(f"counter-guarded-{name} {args} =>", derive("counter", lambda m: f(key, m), h, most, r, range(6), *data[:2], data[2] + K0, L, ""))
                print(f"feedback-guarded-{name} {args} =>", derive("feedback", lambda m: f(key, m), h, most, r, range(6), *data, L, K0))

if __name__ == "__main__":
    main(random.Random(int(sys.argv[1])), int(sys.argv[2]))
