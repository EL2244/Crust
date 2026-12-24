#!/usr/bin/env python3
"""Rfc7516Second.py SEED COUNT: vectors on random inputs from jose_second.py."""
from jose_second import *

for _ in range(count):
    jwe(rng.choice(ALG))
    # The JSON serializations, with "enc" in either shared header
    name, plaintext, aad = rng.choice(list(ENC)), some(), rng.choice([b"", some()])
    cek, n = rng.randbytes(ENC[name]), rng.randrange(1, 4)
    P, U = rng.choice([({"enc": name}, {}), ({"enc": name}, {"cty": "a"}), (None, {"enc": name})])
    P, recipients, elements, keys = P and text(P), "", [], []
    for i in range(n):
        alg = rng.choice([a for a in ALG if n == 1 or a != "ECDH-ES"])
        key, parameters, X, k, cek, EK = manage(alg, name, cek, "P-256")
        header = {"alg": alg, "kid": str(i)} | parameters
        recipients += f" {j(header)} {j([public(key)])} {x(X)} {k}"
        elements.append({"header": header} | ({"encrypted_key": enc(EK)} if EK else {}))
        keys.append(key | {"kid": str(i)})
    iv, C, T = seal(name, cek, (enc(P or "") + ("." + enc(aad) if aad else "")).encode(), plaintext)
    shared = {m: v for m, v in (("protected", P and enc(P)), ("unprotected", U), ("aad", enc(aad))) if v}
    shared |= {"iv": enc(iv), "ciphertext": enc(C), "tag": enc(T)}
    general, flattened = shared | {"recipients": elements}, [shared | e for e in elements]
    print(f"jwe-encrypt-json {x(P)} {j(U)} {x(aad)} {x(plaintext)} x {x(cek)} {x(iv)} {n}{recipients}{table(P)} => "
          f"{out(general)} {' '.join(map(out, flattened))}")
    print(decrypt(text(general), keys, x(plaintext) + " 0" * n, op="jwe-decrypt-json"))
    print(decrypt(text(flattened[-1]), keys, x(plaintext) + " 0", op="jwe-decrypt-json"))
    print(decrypt(text(general), keys[1:], x(plaintext) + " 5" + " 0" * (n - 1) if n > 1 else "fail", op="jwe-decrypt-json"))
