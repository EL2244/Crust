#!/usr/bin/env python3
"""Sp80038aAdd.py SEED COUNT: vectors on random inputs from OpenSSL's libcrypto."""
import ctypes as C, ctypes.util, random, sys
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
lib = C.CDLL(ctypes.util.find_library("crypto"))
lib.EVP_CIPHER_fetch.restype = lib.EVP_CIPHER_CTX_new.restype = C.c_void_p
x = lambda s: "x" + s.hex()

class Param(C.Structure):
    _fields_ = [("key", C.c_char_p), ("type", C.c_uint), ("data", C.c_char_p), ("size", C.c_size_t), ("got", C.c_size_t)]

def encrypt(variant, key, iv, p):
    cipher = C.c_void_p(lib.EVP_CIPHER_fetch(None, b"AES-%d-CBC-CTS" % (8 * len(key)), None))
    ctx, out, n = C.c_void_p(lib.EVP_CIPHER_CTX_new()), C.create_string_buffer(len(p)), C.c_int()
    params = (Param * 2)(Param(b"cts_mode", 4, variant.encode(), 3, 0))
    assert lib.EVP_EncryptInit_ex2(ctx, cipher, key, iv, params) == 1
    assert lib.EVP_EncryptUpdate(ctx, out, C.byref(n), p, len(p)) == 1 and n.value == len(p)
    return out.raw

for _ in range(int(sys.argv[2])):
    key, iv = rng.randbytes(rng.choice([16, 24, 32])), rng.randbytes(16)
    p = rng.randbytes(rng.choice([16, 17, 31, 32, 33, 48, rng.randrange(16, 100)]))
    for variant in "CS1", "CS2", "CS3":
        c, head = encrypt(variant, key, iv, p), f"{x(key)} {x(iv)}"
        print(f"CBC-{variant}-Encryption {head} {x(p)} => {x(c)}\nCBC-{variant}-Decryption {head} {x(c)} => {x(p)}")
        print(f"CBC-{variant}-Encryption {head} {x(p[:15])} => fail\nCBC-{variant}-Decryption {head} {x(p[:15])} => fail")
