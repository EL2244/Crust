#!/usr/bin/env python3
"""Rfc8037Second.py SEED COUNT: vectors on random inputs from jose_second.py."""
from jose_second import *

for _ in range(count):
    jws("EdDSA")
    jwe(rng.choice([a for a in ALG if "ECDH" in a]), rng.choice(["X25519", "X448"]))
    jwk, _ = okp_key(rng.choice(list(OKP)))
    canonical = json.dumps(public(jwk), sort_keys=True, separators=",:")
    print(f"thumbprint {j(jwk)} => {x(canonical)} {x(enc(hashlib.sha256(canonical.encode()).digest()))}")
    print(f"okp {j(jwk)} => {out(jwk)} {x(dec(jwk['x']))} {x(dec(jwk['d']))}")
    print(f"eddsa-sign-why {j(jwk | {'x': enc(flip(dec(jwk['x'])))})} x => fail 5")
