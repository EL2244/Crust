"""Key generation by OpenSSL's library on random octets from a Mersenne Twister, and the program openssl."""
import ctypes as C, random, subprocess
lib, P, rng = C.CDLL("libcrypto.so.3"), C.c_void_p, random.Random(8017)
lib.EVP_PKEY_CTX_new_from_name.restype = lib.EVP_PKEY_CTX_new_from_pkey.restype = P
draw = C.cast(C.CFUNCTYPE(C.c_int, P, C.c_int)(lambda p, n: bool(C.memmove(p, rng.randbytes(n), n))), P)
method = (P * 6)(None, draw, None, None, draw, None)
lib.RAND_set_rand_method(method)

def generate(kind, source, **options):
    """kind is keygen or paramgen, and source the name of an algorithm or generated parameters."""
    new = lib.EVP_PKEY_CTX_new_from_name if isinstance(source, bytes) else lib.EVP_PKEY_CTX_new_from_pkey
    ctx, key = P(new(None, source, None)), P()
    assert getattr(lib, f"EVP_PKEY_{kind}_init")(ctx) == 1
    assert all(lib.EVP_PKEY_CTX_ctrl_str(ctx, o.encode(), str(v).encode()) == 1 for o, v in options.items())
    assert lib.EVP_PKEY_generate(ctx, C.byref(key)) == 1
    return key

def encode(form, key):
    """form is PrivateKey, PUBKEY or KeyParams."""
    out = P()
    size = getattr(lib, "i2d_" + form)(key, C.byref(out))
    return C.string_at(out, size)

def openssl(command, input=None):
    return subprocess.run(["openssl", *command.split()], input=input, capture_output=True, check=True).stdout
