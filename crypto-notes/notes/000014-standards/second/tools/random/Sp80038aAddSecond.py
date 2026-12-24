#!/usr/bin/env python3
"""Sp80038aAddSecond.py SEED COUNT: vectors on random inputs from OpenSSL's libcrypto, which takes whole bytes, and for
other block sizes from strings written as Python's integers."""
import ctypes, ctypes.util, random, sys
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
lib = ctypes.CDLL(ctypes.util.find_library("crypto"))
lib.EVP_CIPHER_fetch.restype = lib.EVP_CIPHER_CTX_new.restype = ctypes.c_void_p
x, bits = lambda s: "x" + s.hex(), lambda v, n: format(v, f"0{n}b")

class Param(ctypes.Structure):
    _fields_ = [("key", ctypes.c_char_p), ("type", ctypes.c_uint), ("data", ctypes.c_char_p),
                ("size", ctypes.c_size_t), ("returned", ctypes.c_size_t)]

def openssl(variant, key, iv, p):
    cipher = ctypes.c_void_p(lib.EVP_CIPHER_fetch(None, f"AES-{8 * len(key)}-CBC-CTS".encode(), None))
    ctx, params = ctypes.c_void_p(lib.EVP_CIPHER_CTX_new()), (Param * 2)(Param(b"cts_mode", 4, variant.encode(), 3, 0))
    out, n = ctypes.create_string_buffer(len(p)), ctypes.c_int()
    assert lib.EVP_EncryptInit_ex2(ctx, cipher, key, iv, params) == 1
    assert lib.EVP_EncryptUpdate(ctx, out, ctypes.byref(n), p, len(p)) == 1 and n.value == len(p)
    return out.raw

def both(variant, k, inverse, iv, p, c):
    print(f"second.CBC-{variant}-Encrypt {k} {iv} {p} => {c}\nsecond.CBC-{variant}-Decrypt {inverse} {iv} {c} => {p}")

for _ in range(int(sys.argv[2])):
    key, iv = rng.randbytes(rng.choice([16, 24, 32])), rng.randbytes(16)
    for length in 16, 17, 31, 32, 33, 48, rng.randrange(16, 90):
        variant, p = rng.choice(["CS1", "CS2", "CS3"]), rng.randbytes(length)
        both(variant, x(key), x(key), x(iv), x(p), x(openssl(variant, key, iv, p)))
    # The cipher on blocks of b bits in Run/Sp80038aSecond.lean.
    b = rng.randrange(1, 20)
    a, iv, n, d = rng.getrandbits(b) | 1, rng.getrandbits(b), rng.randrange(1, 6), rng.choice([1, b, rng.randrange(1, b + 1)])
    d = b if n == 1 else d
    P, C = [rng.getrandbits(b) for _ in range(n - 1)] + [rng.getrandbits(d) << b - d], [iv]
    for p in P:
        C.append((a * int(bits((a * (p ^ C[-1]) + 1) % 2**b, b)[::-1], 2) + 1) % 2**b)
    p, C = "".join(bits(v, b) for v in P)[:(n - 1) * b + d], [bits(v, b) for v in C[1:]]
    head, stolen = "".join(C[:-2]), C[-2][:d] if n > 1 else ""
    kept, swapped = head + stolen + C[-1], head + C[-1] + stolen
    for variant, c in ("CS1", kept), ("CS2", kept if d == b else swapped), ("CS3", swapped):
        both(variant, a, pow(a, -1, 2**b), "b" + bits(iv, b), "b" + p, "b" + c)
        print(f"second.CBC-{variant}-Encrypt {a} b{bits(iv, b)} b{p[:b - 1]} => fail")
        print(f"second.CBC-{variant}-Decrypt {a} b{bits(iv, b)} b{p[:b - 1]} => fail")
    k = rng.randrange(n + 2)
    print(f"second.blocks {b} {k} b{p} =>", *(["b" + p[b * i:b * i + b] for i in range(k)] if k * b <= len(p) else ["fail"]))
