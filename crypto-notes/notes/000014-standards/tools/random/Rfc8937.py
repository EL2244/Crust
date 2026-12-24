#!/usr/bin/env python3
"""Rfc8937.py SEED COUNT: vectors on random inputs, from Ed25519 and HKDF of the Python package cryptography."""
import hashlib, random, sys
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.kdf.hkdf import HKDF
rng = random.Random(int(sys.argv[1]))
HASHES = {"SHA-1": hashes.SHA1(), "SHA-256": hashes.SHA256(), "SHA-384": hashes.SHA384(), "SHA3-256": hashes.SHA3_256()}
x = lambda s: "x" + s.hex() if isinstance(s, bytes) else s

def wrapped(H, salt, G, tag2, n):
    if H.digest_size < n - len(tag2):
        return -1
    return "fail" if G == "fail" else HKDF(H, n, salt, tag2).derive(G) if n else b""

for _ in range(int(sys.argv[2])):
    for name, H in HASHES.items():
        c, sk, tag1, L = rng.randrange(2), rng.randbytes(32), rng.randbytes(rng.randrange(60)), H.digest_size
        salt = (hashlib.sha512(Ed25519PrivateKey.from_private_bytes(sk).sign(tag1)) if c
                else hashlib.new(H.name.replace("-", "_"), sk + tag1)).digest()
        def call():
            tag2 = rng.randbytes(rng.choice([0, 1, 8, rng.randrange(70)]))
            most = L + len(tag2)
            return rng.choice(["fail"] + [rng.randbytes(L)] * 9), tag2, rng.choice([0, L, most, most, rng.randrange(most), most + 1])
        G, tag2, n = call()
        for op in ("wrapper", "TLS"):
            print(f"{op}-{name} {c} {x(sk)} {x(tag1)} {x(G)} {x(tag2)} {n} => {x(wrapped(H, salt, G, tag2, n))}")
        calls = [call() for _ in range(rng.randrange(4))]
        if calls and rng.randrange(3) == 0:  # a G(L), a tag2 or both once more
            (G, tag2, _), (G1, tag21, _), k = calls[0], call(), rng.randrange(3)
            calls.append((G if k != 1 else G1, tag2 if k != 2 else tag21, 1))
        out = [wrapped(H, salt, *c) for c in calls]
        used = [c[:2] for c in calls if c[0] != "fail"]
        unique = len(set(used)) == len(used)
        print(f"concatenated-{name} {c} {x(sk)} {x(tag1)}", *(x(v) for c in calls for v in c), "=>",
              -1 if -1 in out or not unique else "fail" if "fail" in out else x(b"".join(out)))
    uses = [tuple(rng.choice([b"\1", b"\2"]) for _ in range(4)) for _ in range(rng.randrange(5))]
    print("nonces", *(x(v) for u in uses for v in u), f"=> b{int(len(set(uses)) == len(uses))}")
    k = rng.randrange(len(uses) + 1)
    print("apart", k, *(x(v) for u in uses for v in u), f"=> b{int(not {u[1:] for u in uses[:k]} & {u[1:] for u in uses[k:]})}")
    L, tag2 = rng.randrange(9), rng.randbytes(rng.randrange(9))
    for n in (0, L + len(tag2), L + len(tag2) + 1, rng.randrange(20)):
        print(f"bounded {L} {x(tag2)} {n} => b{int(L >= n - len(tag2))}")
