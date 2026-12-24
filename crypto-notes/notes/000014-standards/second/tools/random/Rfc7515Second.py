#!/usr/bin/env python3
"""Rfc7515Second.py SEED COUNT: vectors on random inputs from base64, json and jose_second.py."""
import base64
from jose_second import *

for _ in range(count):
    X = some()
    print(f"base64url-write {x(X)} => {x(enc(X))}\nbase64url-read {x(enc(X))} => {x(X)}")
    print(f"base64-write {x(X)} => {x(base64.b64encode(X))}\nbase64-read {x(base64.b64encode(X))} => {x(X)}")
    s = "".join(rng.choices("AQgw9-_zB", k=rng.randrange(9)))
    print(f"lenient-read {x(s)} => {'fail' if len(s) % 4 == 1 else x(dec(s))}")
    print(f"base64url-read {x(s)} => {'fail' if len(s) % 4 == 1 or enc(dec(s)) != s else x(dec(s))}")
    try: print(f"utf8-read {x(X[:3])} => {x(X[:3].decode())}")
    except ValueError: print(f"utf8-read {x(X[:3])} => fail")
    print(f"x5t {x(X)} => {x(enc(hashlib.sha1(X).digest()))} {x(enc(hashlib.sha256(X).digest()))}")
    jws(rng.choice(SIGNATURES))
    # The JSON serializations, with "alg" in either header
    payload, signers, elements, keys, headers = some(), "", [], [], []
    for i in range(rng.randrange(1, 4)):
        alg = rng.choice(SIGNATURES[:6])
        P, U = rng.choice([({"alg": alg}, {"kid": str(i)}), ({"alg": alg, "kid": str(i)}, {}), (None, {"alg": alg, "kid": str(i)})])
        P = P and text(P)
        key, R, k, S = sign(alg, f"{enc(P or '')}.{enc(payload)}".encode())
        signers += f" {x(P)} {j(U)} {j([key])} {x(R)} {k}"
        elements.append({n: v for n, v in (("protected", P and enc(P)), ("header", U)) if v} | {"signature": enc(S)})
        keys.append(public(key) | {"kid": str(i)}); headers.append(P)
    general, flattened = {"payload": enc(payload), "signatures": elements}, [{"payload": enc(payload)} | e for e in elements]
    print(f"jws-create-json {x(payload)} {len(keys)}{signers}{table(*headers)} => {out(general)} {' '.join(map(out, flattened))}")
    print(validate(text(general), keys, x(payload) + " 0" * len(keys), op="jws-validate-json"))
    print(validate(text(flattened[0]), keys, x(payload) + " 0", op="jws-validate-json"))
    print(validate(text(general), keys[1:], x(payload) + " 5" + " 0" * (len(keys) - 1) if keys[1:] else "fail", op="jws-validate-json"))
