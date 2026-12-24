#!/usr/bin/env python3
"""Rfc10024.py SEED COUNT: handshakes with the TLS server of Python's ssl module, as in Rfc9846.py, if it has the
groups. The results of the operation client are the secrets that the server logs."""
import contextlib, io, sys
from Rfc9846 import *
from cryptography.hazmat.primitives.asymmetric import mlkem

GROUPS = {0x11ec: (0x1d, 768, 32), 0x11eb: (0x17, 768, 65), 0x11ed: (0x18, 1024, 97)}
for i in range(int(sys.argv[2]) // 3 + 3):
    group = list(GROUPS)[i % 3]
    traditional, size, n = GROUPS[group]
    seed, (private, share, exchange) = rng.randbytes(64), key_pair(traditional)
    dk = getattr(mlkem, f"MLKEM{size}PrivateKey").from_seed_bytes(seed)
    join = (lambda k, e: k + e) if group == 0x11ec else (lambda k, e: e + k)
    split = (lambda s: (s[:-n], s[-n:])) if group == 0x11ec else (lambda s: (s[n:], s[:n]))
    secret = lambda s: join(dk.decapsulate(split(s)[0]), exchange(split(s)[1]))
    ek, keys = dk.public_key().public_bytes_raw(), f"{group} {x(seed)} {x(private)}"
    if HYBRID:
        c = Connection(server(0x807), suite := rng.choice(list(SUITES)))
        with contextlib.redirect_stdout(io.StringIO()):
            c.handshake(group, (private, join(ek, share), secret), 0x807)
        print(f"client {suite} {x(seed)} {x(private)} {x(c.M['CH1'])} {x(c.M['SH'])} => {xs(c.logged[:2])}")
    print(f"client-share {keys} => {x(join(ek, share))}")
    K, ciphertext = dk.public_key().encapsulate()
    peer, m = key_pair(traditional)[1], x(rng.randbytes(32))
    print(f"client-secret {keys} {x(join(ciphertext, peer))} => {x(join(K, exchange(peer)))}")
    # A point of small order or off the curve, parts of other lengths, a coefficient out of range, no random bits.
    bad = bytes(32) if n == 32 else flip(peer, 1)
    for s in join(ciphertext, bad), join(ciphertext + b"\0", peer), join(ciphertext[1:], peer), peer, peer[1:]:
        print(f"client-secret {keys} {x(s)} => fail")
    for s in join(ek, bad), join(ek + b"\0", peer), join(ek[1:], peer), join(b"\xff\xff" + ek[2:], peer), peer, peer[1:]:
        print(f"server-secret {group} {x(private)} {m} {x(s)} => fail")
    print(f"server-secret {group} {x(private)} fail {x(join(ek, peer))} => fail")
