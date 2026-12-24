#!/usr/bin/env python3
"""Usage: ./openssl.py libcrypto.so.3 > openssl.vec (OpenSSL 3.0.13)
Scripts of calls, answered by the DRBGs of OpenSSL 3 with its test source as parent."""
import ctypes as C, random, sys
lib, rng, P = C.CDLL(sys.argv[1]), random.Random(90), C.c_void_p
class Param(C.Structure):
    _fields_ = [("key", C.c_char_p), ("type", C.c_uint), ("data", P), ("size", C.c_size_t), ("ret", C.c_size_t)]
def params(**kw):
    """The parameters, and the buffers that must outlive the call."""
    kind = lambda v: (5, v) if isinstance(v, bytes) else (4, v.encode()) if isinstance(v, str) else (1, v.to_bytes(4, sys.byteorder))
    data = [(k.encode(), t, C.create_string_buffer(b, len(b) + 1), len(b)) for k, (t, b) in ((k, kind(v)) for k, v in kw.items())]
    return (Param * (len(kw) + 1))(*(Param(k, t, C.cast(b, P), n, 2**64 - 1) for k, t, b, n in data)), data
lib.EVP_RAND_fetch.restype = lib.EVP_RAND_CTX_new.restype = P
new = lambda name, parent: P(lib.EVP_RAND_CTX_new(P(lib.EVP_RAND_fetch(None, name, None)), parent))
def put(ctx, **kw):
    p, keep = params(**kw)
    assert lib.EVP_RAND_CTX_set_params(ctx, p)
size, x = C.c_size_t, lambda b: "x" + b.hex()
HASH = [("SHA-1", 128), ("SHA-224", 192), ("SHA-512/224", 192), ("SHA-256", 256), ("SHA-512/256", 256), ("SHA-384", 256), ("SHA-512", 256)]
cases = [(f"Hash_DRBG-{h}", b"HASH-DRBG", dict(digest=h), s, 0) for h, s in HASH]
cases += [(f"HMAC_DRBG-{h}", b"HMAC-DRBG", dict(digest=h, mac="HMAC"), s, 0) for h, s in HASH]
for k in 128, 192, 256:
    cases += [(f"CTR_DRBG-{'df-' * df}AES-{k}", b"CTR-DRBG", dict(cipher=f"AES-{k}-CTR", use_derivation_function=df), k,
               0 if df else k // 8 + 16) for df in (0, 1)]
for op, name, how, s, fixed in cases * 3:
    source = new(b"TEST-RAND", None)
    put(source, strength=256)
    assert lib.EVP_RAND_instantiate(source, 256, 0, None, size(0), None)
    drbg, top = new(name, source), fixed or 64
    put(drbg, **how)
    entropy = lambda: rng.randbytes(fixed or rng.randrange(s // 8, 65))
    text = lambda: rng.randbytes(rng.choice([0, 1, top, rng.randrange(top)]))
    e, nonce, pers = entropy(), b"" if fixed else rng.randbytes(rng.randrange(s // 16, 33)), text()
    put(source, test_entropy=e, test_nonce=nonce)
    assert lib.EVP_RAND_instantiate(drbg, s, 1, pers, size(len(pers)), None)
    call = lambda p: f"{s} {8 * fixed or s} {8 * top} {p} "
    line = f"{op} {s} 1 {8 * top} {0 if fixed else 256} {8 * top} {8 * top} 4096 1000 128 1 0 {x(e)} 1 {s} 1 {x(pers)} {x(nonce)}"
    want = call(1) + "0"
    for _ in range(5):
        a, n, pr, reseed = text(), rng.choice([1, 16, 20, 64, 65, rng.randrange(1, 100)]), rng.random() < .25, rng.random() < .2
        if pr or reseed:
            e = entropy()
            put(source, test_entropy=e)
            line, want = line + f" 0 {x(e)}", want + " " + call(int(pr)).strip()
        if reseed:
            assert lib.EVP_RAND_reseed(drbg, pr, None, size(0), a, size(len(a)))
            line, want = line + f" 2 0 {int(pr)} {x(a)}", want + " 0"
        else:
            out = C.create_string_buffer(n)
            assert lib.EVP_RAND_generate(drbg, out, size(n), s, pr, a, size(len(a)))
            line, want = line + f" 3 0 {8 * n} {s} {int(pr)} {x(a)}", want + " " + x(out.raw)
    print(line, "=>", want)
