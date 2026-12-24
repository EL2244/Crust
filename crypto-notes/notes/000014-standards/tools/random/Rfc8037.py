#!/usr/bin/env python3
"""Rfc8037.py SEED COUNT: "OKP" keys on random inputs. The primitives are from the package cryptography and from
Python, and are composed as the text says."""
import hashlib, os, random, sys
from cryptography.hazmat.primitives.asymmetric import ed448, ed25519, x448, x25519
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.keywrap import aes_key_wrap
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "convert"))
from Rfc7515 import b64, text, unb64, x
from Rfc7516 import decrypt, encrypt
from Rfc7518 import concat_kdf, public
rng = random.Random(int(sys.argv[1]))
some = lambda n=40: rng.randbytes(rng.randrange(n))
flip = lambda s: (int.from_bytes(s) ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s))
without = lambda o, name: {n: v for n, v in o.items() if n != name}
CRV = {"Ed25519": (ed25519.Ed25519PrivateKey, 32), "Ed448": (ed448.Ed448PrivateKey, 57),
       "X25519": (x25519.X25519PrivateKey, 32), "X448": (x448.X448PrivateKey, 56)}

def key(crv):
    d = rng.randbytes(CRV[crv][1])
    k = CRV[crv][0].from_private_bytes(d)
    return {"kty": "OKP", "crv": crv, "x": b64(k.public_key().public_bytes_raw()), "d": b64(d)}, k

def keys(crv):
    k, _ = key(crv)
    print(f"OKP.Private {x(dict(reversed(k.items())) | {'kid': 1})} => {x(k)}\nOKP.Public {x(public(k) | {'kid': 1})} => {x(public(k))}")
    print(f"OKP.Public {x(k)} => fail")
    for n in k:
        for bad in without(k, n), k | {n: 1}, k | {n: b64(unb64(k["x"]) + b"0")}, k | {n: b64(unb64(k["x"])[1:])}, k | {n: "EC"}:
            print(f"OKP.Private {x(bad)} => fail\nOKP.Public {x(without(bad, 'd'))} => {x(public(k) if n == 'd' else None)}")
    print(*(f"RecommendedKeyLength {x(k, n)} => {int(crv != 'X448' or n == 256)}" for n in (128, 255, 256, 257)), sep="\n")
    print(f"strength {x(k)} => {x({'X25519': 126, 'X448': 223}.get(crv))}")
    print(*(f"OKP.RecommendedEpk {x(public(k) | more)} => {int(not more)}" for more in ({}, {"y": ""}, {"kid": ""})), sep="\n")
    canonical = text(dict(sorted(public(k).items())))
    print(f"thumbprint {x(public(k))} => {x(canonical, b64(hashlib.sha256(canonical.encode()).digest()))}")

def signatures(crv):
    (k, secret), M = key(crv), some()
    s, other = secret.sign(M), k | {"crv": "X25519"}
    print(f"EdDSA.sign {x(k, 'EdDSA', M)} => {x(s)}\nEdDSA.sign {x(k, crv, M)} => fail")
    print(f"EdDSA.sign {x(k | {'x': b64(flip(unb64(k['x'])))}, 'EdDSA', M)} => fail")
    for alg, m, t, want in ("EdDSA", M, s, 1), (crv, M, s, 0), ("EdDSA", M + b"0", s, 0), ("EdDSA", M, flip(s), 0), \
            ("EdDSA", M, s + bytes(1), 0), ("EdDSA", M, s[:-1], 0):
        print(f"EdDSA.validate {x(rng.randrange(2), public(k), alg, m, t)} => {want}")
    if crv == "Ed25519":
        print(f"EdDSA.sign {x(other, 'EdDSA', M)} => fail\nEdDSA.validate {x(1, public(other), 'EdDSA', M, s)} => 0")
    # These subtypes are not used for ECDH-ES.
    print(f"ephemeralPublic {x(public(k), unb64(k['d']))} => fail\nproducer.Z {x(0, public(k), unb64(k['d']), public(k))} => fail")
    print(f"recipient.Z {x(k, public(k))} => fail")

def agreement(crv):
    (k, secret), (e, ephemeral), (o, _) = key(crv), key(crv), key("X448" if crv == "X25519" else "X25519")
    Z, d, cek, p, iv = ephemeral.exchange(secret.public_key()), unb64(e["d"]), rng.randbytes(24), some(), rng.randbytes(12)
    print(f"ephemeralPublic {x(public(k), d)} => {x(public(e))}\nproducer.Z {x(0, public(k), d, public(e))} => {x(Z)}")
    zero = {"x": b64(bytes(len(d)))}
    print(f"recipient.Z.checked {x(k, public(e))} => {x(Z)}\nrecipient.Z.checked {x(k, public(e) | zero)} => fail")
    print(f"recipient.Z.checked {x(k, public(e) | {'x': b64(b'\1' + bytes(len(d) - 1))})} => fail")
    for checks in 0, 1:
        print(f"producer.Z {x(checks, public(k) | zero, d, public(e))} => {x(None if checks else bytes(len(d)))}")
    print(f"recipient.Z {x(k, public(e))} => {x(Z)}\nrecipient.Z {x(k, public(e) | {'x': b64(bytes(len(d)))})} => {x(bytes(len(d)))}")
    for bad in public(k), e, public(o), public(e) | {"crv": "Ed25519"}, {}:
        print(f"producer.Z {x(0, public(k), d, bad)} => fail")
        print(f"recipient.Z {x(k, bad)} => fail" if bad != public(k) else f"EdDSA.sign {x(k, 'EdDSA', p)} => fail")
    for alg, size, parties in ("ECDH-ES", 24, {}), ("ECDH-ES+A128KW", 16, {"apu": "QQ"}), ("ECDH-ES+A192KW", 24, {"apu": "QQ", "apv": "Qg"}), \
            ("ECDH-ES+A256KW", 32, {}), ("ECDH-ES+A256KW", 32, {"apu": "QQ", "apv": "QQ"}), ("A192KW", 24, {}), ("ECDH", 24, {}):
        header = {"alg": alg, "enc": "A192GCM", "epk": public(e)} | parties
        K = concat_kdf(Z, header, "A192GCM" if alg == "ECDH-ES" else alg, size)
        c = AESGCM(K if alg == "ECDH-ES" else cek).encrypt(iv, p, b64(text(header).encode()).encode())
        jwe = ".".join(map(b64, [text(header).encode(), b"" if alg == "ECDH-ES" else aes_key_wrap(K, cek), iv, c[:-16], c[-16:]]))
        line = encrypt(jwe, [(public(k), d)], p, cek, op="OKP")
        good = alg[:7] == "ECDH-ES" and parties.get("apu", 0) != parties.get("apv", 1)
        print(line if good else line.split("=>")[0] + "=> fail")
        print(decrypt(jwe, [k], (p, 1) if good else None, op="OKP"))

print(f"OKP.classes => {x('OKP crv x', 'OKP d')}\nOKP.requirements => {x(*(n + ' Optional' for n in ('OKP', 'EdDSA', *CRV)))}")
for _ in range(-(-int(sys.argv[2]) // 10)):
    for crv in CRV:
        keys(crv)
        (signatures if crv[0] == "E" else agreement)(crv)
