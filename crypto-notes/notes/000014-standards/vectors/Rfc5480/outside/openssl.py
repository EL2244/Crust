#!/usr/bin/env python3
"""Usage: ./openssl.py > ../openssl.vec (OpenSSL 3.0.13 and PyCryptodome 4.6.0)
Public keys and parameters from OpenSSL. The refusals of hybrid points and explicit curves are written from the text."""
import os, sys
from Crypto.Util.asn1 import DerBitString, DerInteger, DerSequence
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../Rfc8017/outside"))
from libcrypto import encode, generate, openssl
x, parts, bits = lambda s: "x" + s.hex(), lambda X: list(DerSequence().decode(X)), lambda X: DerBitString().decode(X).value

for name in """prime192v1 sect163k1 sect163r2 secp224r1 sect233k1 sect233r1 prime256v1 sect283k1 sect283r1 secp384r1
               sect409k1 sect409r1 secp521r1 sect571k1 sect571r1""".split():
    key = encode("PrivateKey", generate("keygen", b"EC", ec_paramgen_curve=name))
    public = lambda option: openssl("ec -inform DER -pubout -outform DER " + option, key)
    n, Q = parts(openssl(f"ecparam -name {name} -param_enc explicit -outform DER"))[4], bits(parts(public(""))[1])[1:]
    for form in "uncompressed", "compressed":
        print("point", x(public("-conv_form " + form)), "=>", n, int.from_bytes(Q[:len(Q) // 2]), int.from_bytes(Q[len(Q) // 2:]))
    for option in "-conv_form hybrid", "-param_enc explicit":
        print("public", x(public(option)), "=> fail")

for op, algorithm, options in [("dss-parms", b"DSA", {"dsa_paramgen_bits": 1024}),
                               ("domain-parameters", b"DHX", {"dh_paramgen_prime_len": 1024}),
                               ("domain-parameters", b"DHX", {"dh_rfc5114": 1})]:
    parameters = generate("paramgen", algorithm, **options)
    X = encode("KeyParams", parameters)
    v = parts(X)
    if algorithm == b"DHX":  # no j, and the seed and the counter if there are any
        v[3:] = ["fail"] + [w for seed, c in map(parts, v[3:]) for w in ("b" + "".join(f"{o:08b}" for o in bits(seed)), c)]
    y = bits(parts(encode("PUBKEY", generate("keygen", parameters)))[1])
    print(op, x(X), "=>", *v)
    print("dsa-key", x(y), "=>", DerInteger().decode(y).value)
