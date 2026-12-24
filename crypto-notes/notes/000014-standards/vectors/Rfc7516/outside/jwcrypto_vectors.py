#!/usr/bin/env python3
"""Usage: pip install jwcrypto==1.6.1 && ./jwcrypto_vectors.py (the keys are new in each run)
Writes jws.json, jwe.json, okp-jws.json and okp-jwe.json, which are kept as jwcrypto.json for RFC 7515 and RFC 7516,
and as jwcrypto-jws.json and jwcrypto-jwe.json for RFC 8037."""
import json, os, zlib
from jwcrypto import jwe, jwk, jws
from jwcrypto.common import base64url_decode, base64url_encode
key = lambda **k: jwk.JWK.generate(**k)
out = lambda k: k.export(as_dict=True, private_key=True)
rsa, curves = key(kty="RSA", size=2048), {n: key(kty="EC", crv=f"P-{n}") for n in (256, 384, 521)}
okp = {c: key(kty="OKP", crv=c) for c in ("Ed25519", "Ed448", "X25519", "X448")}

def sign(alg, k):
    s = jws.JWS(os.urandom(17))
    s.allowed_algs = [alg]
    s.add_signature(k, alg, json.dumps({"alg": alg}))
    return out(k), s.serialize(compact=True)

def encrypt(recipients, enc, serialization, more={}, aad=None):
    """In the JSON serializations "alg" is in the per-recipient header."""
    pt = "Live long and prosper. " * 2
    protected = {"enc": enc, **more, **({} if serialization else {"alg": recipients[0][0]})}
    e = jwe.JWE(pt.encode(), json.dumps(protected), json.dumps({"jku": "https://a.example"}) if serialization else None, aad,
                [a for a, _ in recipients] + [enc])
    for alg, k in recipients:
        e.add_recipient(k, json.dumps({"alg": alg}) if serialization else None)
    case = {"keys": [out(k) for _, k in recipients], "plaintext": pt, "serialization": serialization,
            "jwe": e.serialize(compact=not serialization)}
    if "zip" in more:
        case["compressed"] = zlib.compress(pt.encode())[2:-4].hex()
    return case

ENC = {"A128CBC-HS256": 256, "A192CBC-HS384": 384, "A256CBC-HS512": 512, "A128GCM": 128, "A192GCM": 192, "A256GCM": 256}
signed = [sign(a + n, k) for n in ("256", "384", "512") for a, k in
          [("HS", key(kty="oct", size=512)), ("RS", rsa), ("PS", rsa), ("ES", curves[521 if n == "512" else int(n)])]]
cases, encs = [], list(ENC) * 9
for alg in ["RSA1_5", "RSA-OAEP", "RSA-OAEP-256"]:
    cases.append(encrypt([(alg, rsa)], encs.pop(), 0))
for n, h in (128, 256), (192, 384), (256, 512):
    cases += [encrypt([(f"A{n}{m}KW", key(kty="oct", size=n))], encs.pop(), s) for m in ("", "GCM") for s in (0, 2)]
    cases.append(encrypt([(f"PBES2-HS{h}+A{n}KW", jwk.JWK.from_password("a password"))], encs.pop(), 0, {"p2c": 1000}))
cases += [encrypt([("dir", key(kty="oct", size=n))], e, 0) for e, n in ENC.items()]
parties = {"apu": base64url_encode("Alice"), "apv": base64url_encode("Bob")}
agreed = lambda keys: [encrypt([(alg, k)], encs.pop(), 0, parties if i % 2 else {})
    for k in keys for i, alg in enumerate(["ECDH-ES", "ECDH-ES+A128KW", "ECDH-ES+A192KW", "ECDH-ES+A256KW"])]
cases += agreed(curves.values())
cases.append(encrypt([("RSA-OAEP", rsa), ("A128KW", key(kty="oct", size=128)), ("ECDH-ES+A256KW", curves[384])], "A256GCM", 1,
                     aad=b"additional"))
cases.append(encrypt([("A256KW", key(kty="oct", size=256))], "A128CBC-HS256", 2, {"zip": "DEF"}, b"more"))
for name, v in ("jws", signed), ("jwe", cases), ("okp-jws", [sign("EdDSA", okp[c]) for c in ("Ed25519", "Ed448")]), \
        ("okp-jwe", agreed([okp["X25519"], okp["X448"]])):
    open(name + ".json", "w").write("[" + ",\n".join(map(json.dumps, v)) + "]\n")
