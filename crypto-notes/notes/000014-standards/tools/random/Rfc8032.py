#!/usr/bin/env python3
"""Rfc8032.py SEED COUNT: the five schemes from PyCryptodome and the package cryptography, SHAKE256 from hashlib,
and section 3 on small curves from a direct computation."""
import hashlib, os, random, sys
from Crypto.Hash import SHA512, SHAKE256
from Crypto.Signature import eddsa
from cryptography.hazmat.primitives.asymmetric import ed25519, ed448
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "convert"))
from Rfc8032 import public, sign, verify
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
bits = lambda s: "b" + "".join(map(str, s))
octets = lambda s: bytes(sum(b << j for j, b in enumerate(s[i:i + 8])) for i in range(0, len(s), 8))
number = lambda s: sum(b << i for i, b in enumerate(s))

def shake_bits(s, n):
    """SHAKE256 on bits, through the padding byte of TurboSHAKE's interface, with 24 rounds."""
    from Crypto.Hash.keccak import _raw_keccak_lib as lib
    from Crypto.Util._raw_api import VoidPointer, c_size_t, c_ubyte, c_uint8_ptr, create_string_buffer, get_raw_buffer
    s = s + [1, 1, 1, 1, 1]
    last = (len(s) - 1) // 8 * 8
    if number(s[last:]) == 0x80:
        raise ValueError
    state, out = VoidPointer(), create_string_buffer(-(-n // 8))
    lib.keccak_init(state.address_of(), c_size_t(64), c_ubyte(24))
    data = octets(s[:last])
    lib.keccak_absorb(state.get(), c_uint8_ptr(data), c_size_t(len(data)))
    lib.keccak_squeeze(state.get(), out, c_size_t(len(out)), c_ubyte(number(s[last:])))
    return [b >> j & 1 for b in get_raw_buffer(out) for j in range(8)][:n]

def small():
    prime = lambda n: n > 1 and all(n % i for i in range(2, n))
    while True:
        p = rng.choice([n for n in range(11, 60) if prime(n)])
        a, d = rng.randrange(1, p) ** 2 % p, rng.randrange(1, p)
        E = [(x, y) for x in range(p) for y in range(p) if (a * x * x + y * y - 1 - d * x * x * y * y) % p == 0]
        c = rng.choice([2, 3])
        L = len(E) >> c
        if pow(d, p // 2, p) != 1 and L << c == len(E) and L > 2 and prime(L):
            break
    def add(P, Q):
        t = d * P[0] * Q[0] * P[1] * Q[1]
        return ((P[0] * Q[1] + Q[0] * P[1]) * pow(1 + t, -1, p) % p, (P[1] * Q[1] - a * P[0] * Q[0]) * pow(1 - t, -1, p) % p)
    def mul(k, P):
        R = (0, 1)
        for _ in range(k % len(E)):
            R = add(R, P)
        return R
    B = rng.choice([P for P in E if P != (0, 1) and mul(L, P) == (0, 1)])
    b = p.bit_length() + rng.randrange(1, 4)
    n = rng.randrange(c, b)
    field = lambda x: [x >> i & 1 for i in reversed(range(b - 1))]
    enc = lambda P: field(P[1]) + [int(field(P[0]) > field(-P[0] % p))]
    parse = {tuple(enc(P)): P for P in E}
    H = lambda x: shake_bits(x, 2 * b)
    for _ in range(6):
        k, M = ([rng.randrange(2) for _ in range(m)] for m in (b, rng.randrange(20)))
        h = H(k)
        s = 2**n + sum(2**i * h[i] for i in range(c, n))
        A, r = enc(mul(s, B)), number(H(h[b:] + M[::-1]))
        S = (r + number(H(enc(mul(r, B)) + A + M[::-1])) * s) % L
        sig = enc(mul(r, B)) + [S >> i & 1 for i in range(b)]
        S2 = rng.choice([S, S + L, rng.randrange(L), rng.randrange(L)])
        A2, R2 = (rng.choice([X, enc(rng.choice(E)), [rng.randrange(2) for _ in X]]) for X in (A, sig[:b]))
        ok = tuple(A2) in parse and tuple(R2) in parse and S2 < L and mul(2**c * S2, B) == add(
            mul(2**c, parse[tuple(R2)]), mul(2**c * number(H(R2 + A2 + M[::-1])), parse[tuple(A2)]))
        print("small", p, b, c, n, L, d, a, *B, bits(k), bits(M), bits(A2), bits(R2 + [S2 >> i & 1 for i in range(b)]),
              "=>", bits(A), bits(sig), "1" if ok else "fail", *parse.get(tuple(A2), ["fail"]))

for i in range(int(sys.argv[2])):
    name, n, other = [("Ed25519", 32, ed25519.Ed25519PrivateKey), ("Ed448", 57, ed448.Ed448PrivateKey)][i % 2]
    k, M = rng.randbytes(n), rng.randbytes(rng.randrange(300))
    v = rng.choice([0, 1, 2] if n == 32 else [0, 2])
    C = b"" if (n, v) == (32, 0) else rng.randbytes(rng.choice([1, 255, rng.randrange(1, 256)]))
    key = eddsa.import_private_key(k)
    A = key.public_key().export_key(format="raw")
    sig = eddsa.new(key, "rfc8032", C).sign((SHA512 if n == 32 else SHAKE256).new(M) if v == 2 else M)
    assert A == other.from_private_bytes(k).public_key().public_bytes_raw()
    assert C or v or sig == other.from_private_bytes(k).sign(M)
    print(*public(name, k.hex(), A.hex()), *sign(name, v, C.hex(), k.hex(), M.hex(), sig.hex()),
          *verify(name, v, C.hex(), A.hex(), M.hex(), sig.hex(), True), sep="\n")
    y = rng.randrange(300)
    print(f"SHAKE256 x{M.hex()} {y} => x{hashlib.shake_256(M).hexdigest(y)}")
    s = [rng.randrange(2) for _ in range(rng.randrange(30))]
    print(f"octets {bits(s)} => x{number(s).to_bytes(-(-len(s) // 8), 'little').hex()}")
    try:
        small()
    except ValueError:
        pass
