#!/usr/bin/env python3
"""Rfc7518Second.py SEED COUNT: vectors on random inputs from jose_second.py."""
from jose_second import *

for i in range(count):
    n = rng.getrandbits(rng.randrange(1, 80))
    print(f"uint-write {n} => {j(uint(n))}\nuint-read {j(uint(n))} => {n}\nuint-read {j(enc(b'\0' + dec(uint(n))))} => fail")
    alg, M = SIGNATURES[i % len(SIGNATURES)], some()
    key, X, k, S = sign(alg, M)
    print(f"sign {x(alg)} {j(key)} {x(X)} {k} {x(M)} => {x(S)}")
    for message, signature, result in (M, S, 1), (M + b"\0", S, "fail" if S else 1), (M, S + b"\0", "fail"), (M, b"\0" + S, "fail"):
        print(f"validate {x(alg)} {j(public(key))} {x(message)} {x(signature)} => {result}")
    for name, length in ENC.items():
        K, A, P = rng.randbytes(length), some(), some()
        iv, C, T = seal(name, K, A, P)
        head = f"content {x(name)} {x(K)} {x(iv)}"
        print(f"{head} {x(A)} {x(P)} => {x(C)} {x(T)}\n{head} {x(A)} {x(C)} {x(T)} => {x(P)}")
        print(f"{head} {x(A + b'0')} {x(C)} {x(T)} => fail\n{head} {x(A)} {x(C + T[:1])} {x(T[1:])} => fail")
    alg, name = ALG[i % len(ALG)], rng.choice(list(ENC))
    key, parameters, X, k, cek, EK = manage(alg, name, rng.randbytes(ENC[name]))
    h = {"alg": alg, "enc": name} | parameters
    print(f"manage 0 {j(public(key))} {j(h)} {x(X)} {k} {len(cek)} {x(cek)} => {x(cek)} {x(EK)}")
    print(f"manage 1 {j(key)} {j(h)} x 1 {len(cek)} {x(EK)} => {x(cek)}")
    print(f"manage 1 {j(key)} {j(h)} x 1 {len(cek)} {x(EK + b'0')} => fail")
    for p in parameters.keys() - {"apu", "apv"}:
        print(f"manage-why 1 {j(key)} {j({n: v for n, v in h.items() if n != p})} x 1 {len(cek)} {x(EK)} => fail 4")
    Z, info, n = some(), some(), rng.randrange(1, 100)
    print(f"concat-kdf {x(Z)} {x(info)} {n} => {x(ConcatKDFHash(SHA[256], n, info).derive(Z))}")
    jwk, _ = ec_key(rng.choice(list(CURVES)))
    print(f"jwk {j(jwk)} => {out(jwk)} {x('Recommended+')} {jwk['crv'][2:]} " + " ".join(str(number(jwk, c)) for c in "xyd"))
jwk, _ = rsa_key(2047)
print(f"validate-why {x('RS256')} {j(jwk)} x x => fail 5")
