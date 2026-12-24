#!/usr/bin/env python3
"""Sp80056c.py SEED COUNT: vectors on random inputs from the SSKDF, KBKDF and HKDF of the openssl command and from
the package cryptography. Extraction is an outside MAC, and double-pipeline mode is composed in Sp800108.py."""
import hashlib, random, sys
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.kdf.concatkdf import ConcatKDFHash, ConcatKDFHMAC
from Sp800108 import HASHES, bits, choice, derive, mac, octets, openssl, x
rng = random.Random(int(sys.argv[1]))
cut = lambda s, L: x(octets(bits(s)[:L]))

for turn in range(int(sys.argv[2])):
    s = format(rng.getrandbits(99), "099b")[:rng.randrange(30)]
    print(f"regroup b{s} => b{''.join(s[i:i + 8][::-1] for i in range(0, len(s), 8))}")
    Z, T, info, salt = (rng.randbytes(rng.randrange(1, n)) for n in (99, 30, 60, 200))
    L = [1, 15000][turn % 2] if turn % 10 < 2 else rng.randrange(1, 2000)
    n, size = (L + 7) // 8, 32 + 8 * len(Z + info)
    for name, h in [*HASHES.items()][turn % 4::4]:
        digest, algorithm, head = h.replace("_", "-"), getattr(hashes, h.upper())(), f"{x(Z)} {x(info)} {L}"
        print(f"OneStep-{name} {head} {size} => {cut(openssl('SSKDF', n, digest=digest, key=Z, info=info), L)}")
        print(f"OneStep-{name} {head} {size + 1} => {cut(ConcatKDFHash(algorithm, n, info).derive(Z), L)}")
        print(f"OneStep-{name} {head} {size - 1} => fail")
        outside = lambda salt: cut(openssl("SSKDF", n, mac="HMAC", digest=digest, key=Z, info=info, salt=salt), L)
        for given, used in (x(salt), salt), (0, b""), ("x", b""), (f"x {x(T)}", T), (f"{x(salt)} {x(T)}", salt):
            print(f"OneStep-HMAC-{name} {head} {size} {given} => {outside(used)}")
        if "SHA3" not in name:
            print(f"OneStep-HMAC-{name} {head} {size} {x(salt)} => {cut(ConcatKDFHMAC(algorithm, n, salt, info).derive(Z), L)}")
        print(f"OneStep-HMAC-{name} {head} {size - 1} 0 => fail")
        out = openssl("HKDF", n, digest=digest, key=Z + T, salt=salt, info=info)
        print(f"TwoStep-feedback-HMAC-{name} 8 x000401 {x(salt)} {x(Z)} {x(T)} x {x(info)} x {L} x => {cut(out, L)}")
    for name in "KMAC128", "KMAC256":
        for size_H in [20, 28, 32, 48, 64][turn % 5], n:
            length = 8 * n if size_H == n else L
            outside = lambda salt: cut(openssl("SSKDF", n, mac=name, maclen=size_H, key=Z, info=info, salt=salt), length)
            for given, used in (x(salt + T * 4), salt + T * 4), (0, b""), ("x", b""), (f"x {x(T * 4)}", T * 4):
                print(f"OneStep-{name} {x(Z)} {x(info)} {length} {size} {8 * size_H} {given} => {outside(used)}")
        print(f"OneStep-{name} {x(Z)} {x(info)} {L} {size - 1} 256 0 => fail")
    for name in [*("HMAC-" + h for h in HASHES), "CMAC-AES128", "CMAC-AES192", "CMAC-AES256"][turn % 5::5]:
        prf, width = ("CMAC-AES128", int(name[8:]) // 8) if "CMAC" in name else (name, hashlib.new(HASHES[name[5:]]).block_size)
        given = rng.choice([b"", rng.randbytes(width if "CMAC" in name else rng.randrange(1, 200))])
        KDK = mac(name, given or bytes(width), Z + T)
        head = f"32 0 {x(given) if given else 0} {x(Z)} {x(T)}"
        for mode in "counter", "feedback", "pipeline":
            args, outs = [], []
            for _ in range(rng.randrange(2, 4)):
                label, m, iv = rng.randbytes(5), rng.randrange(1, 99), rng.randbytes(len(KDK)) * (mode == "feedback")
                args.append(f"{x(label)} {x(info)} {x((8 * m).to_bytes(4))} {8 * m} {x(iv)}")
                outs.append(x(openssl("KBKDF", m, key=KDK, salt=label, info=info, mode=mode, seed=iv, **choice(prf)))
                    if mode != "pipeline" else derive(mode, lambda s: bits(mac(prf, KDK, octets(s))), 8 * len(KDK), 2 ** 60, 32,
                        range(6), bits(label), bits(info), bits((8 * m).to_bytes(4)), 8 * m, ""))
            print(f"TwoStep-{mode}-{name} {head} {args[0]} => {outs[0]}")
            print(f"Multiple-{mode}-{name} {head} {' '.join(args)} => {' '.join(outs)}")
            print(f"Multiple-{mode}-{name} {head} {args[0]} => fail")
            print(f"Multiple-{mode}-{name} {head} {' '.join(args)} {args[0]} => fail")
            for place in 0, 1:
                print(f"Multiple-{mode}-{name} {head} {' '.join(args[:place] + [f'x x x {2 ** 42} x'] + args[place:])} => fail")
