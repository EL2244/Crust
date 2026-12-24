#!/usr/bin/env python3
"""Usage: ./openssl.py > ../openssl.vec (OpenSSL 3.0.13 and cryptography 51.0.1, with keys that are new in each run)
RSASVE and the estimate of security strength as libcrypto 3 computes them."""
import ctypes as C
from cryptography.hazmat.primitives import serialization as S
from cryptography.hazmat.primitives.asymmetric import rsa

lib = C.CDLL("libcrypto.so.3")
for f in "d2i_AutoPrivateKey EVP_PKEY_CTX_new_from_pkey OSSL_PARAM_BLD_new OSSL_PARAM_BLD_to_param".split():
    getattr(lib, f).restype = C.c_void_p
P = C.c_void_p

def context(key, init):
    ctx, b = P(lib.EVP_PKEY_CTX_new_from_pkey(None, key, None)), P(lib.OSSL_PARAM_BLD_new())
    lib.OSSL_PARAM_BLD_push_utf8_string(b, b"operation", b"RSASVE", 0)
    assert init(ctx, P(lib.OSSL_PARAM_BLD_to_param(b))) == 1
    return ctx

for bits in 2048, 2050, 2056:
    k = rsa.generate_private_key(65537, bits)
    der = k.private_bytes(S.Encoding.DER, S.PrivateFormat.PKCS8, S.NoEncryption())
    key = P(lib.d2i_AutoPrivateKey(None, C.byref(C.c_char_p(der)), len(der)))
    v, size = k.private_numbers(), (bits + 7) // 8
    ct, z, a, b = C.create_string_buffer(size), C.create_string_buffer(size), C.c_size_t(size), C.c_size_t(size)
    assert lib.EVP_PKEY_encapsulate(context(key, lib.EVP_PKEY_encapsulate_init), ct, C.byref(a), z, C.byref(b)) == 1
    print(f"GENERATE {v.public_numbers.n} 65537 2 x{z.raw.hex()} fail => x{z.raw.hex()} x{ct.raw.hex()}")
    ct = bytes([0]) + ct.raw[1:]
    assert lib.EVP_PKEY_decapsulate(context(key, lib.EVP_PKEY_decapsulate_init), z, C.byref(b), ct, C.c_size_t(size)) == 1
    print(f"RECOVER 1 {v.p} {v.q} {v.d} x{ct.hex()} => x{z.raw.hex()}")

lib.RSA_new.restype = lib.BN_new.restype = P
for bits in [*range(64, 6900, 62), *range(7000, 7600, 62), *range(7700, 14900, 62)]:
    key, n, e = P(lib.RSA_new()), P(lib.BN_new()), P(lib.BN_new())
    lib.BN_set_bit(n, bits - 1), lib.BN_set_word(e, 3), lib.RSA_set0_key(key, n, e, None)
    s = lib.RSA_security_bits(key)
    print(f"ES {bits} => {s} {int(bits >= 2048)}")
