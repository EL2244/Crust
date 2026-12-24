#!/usr/bin/env python3
"""Fips202.py SEED COUNT: vectors on random inputs from hashlib and, if it is installed, PyCryptodome, whose
Keccak takes any capacity, 12 or 24 rounds and up to six bits after the last whole byte."""
import hashlib, random, sys
rng = random.Random(int(sys.argv[1]))
try:
    from Crypto.Hash.keccak import _raw_keccak_lib as lib
    from Crypto.Util._raw_api import VoidPointer, c_size_t, c_ubyte, c_uint8_ptr, create_string_buffer, get_raw_buffer
except ImportError:
    lib = None

def sponge(nr, c, m, n, suffix, d):
    """SPONGE[KECCAK-p[1600, nr], pad10*1, 1600 - c] on the first n bits of m and the suffix."""
    last = (m[n // 8] & ((1 << n % 8) - 1)) | int("1" + suffix[::-1], 2) << n % 8
    state, out = VoidPointer(), create_string_buffer(d // 8)
    assert last < 128 and lib.keccak_init(state.address_of(), c_size_t(c // 8), c_ubyte(nr)) == 0
    assert lib.keccak_absorb(state.get(), c_uint8_ptr(m[:n // 8]), c_size_t(n // 8)) == 0
    assert lib.keccak_squeeze(state.get(), out, c_size_t(d // 8), c_ubyte(last)) == 0
    return get_raw_buffer(out).hex()

print("B =>", *(hashlib.new(f"sha3_{k}").block_size for k in (224, 256, 384, 512)))
# rc(t) is the constant term of x^t modulo x^8 + x^6 + x^5 + x^4 + 1, forwards and backwards from t = 0.
up = down = 1
for t in range(600):
    print(f"rc {t} => b{up & 1}\nrc {-t} => b{down & 1}")
    up, down = up << 1 ^ (0x171 if up & 0x80 else 0), (down ^ (0x171 if down & 1 else 0)) >> 1

# The extreme capacities, on outputs of no bits.
print("KECCAK 1 x 0 0 => x\nKECCAK 1599 x 0 0 => x\nSPONGE 1 1 x 0 0 => x\nSPONGE 1 1599 x 0 0 => x")

for _ in range(int(sys.argv[2])):
    size = rng.choice([rng.randrange(400), rng.choice([72, 104, 136, 144, 168]) * rng.randrange(1, 3) + rng.randrange(-2, 2)])
    m, d = rng.randbytes(size + 1), 8 * rng.choice([rng.randrange(400), 136, 168, 272])
    line = lambda op, bits, rest, out: print(f"{op} x{m.hex()} {8 * size + bits}{rest} => x{out}")
    for k in (224, 256, 384, 512):
        h = hashlib.new(f"sha3_{k}", m[:size])
        line(f"SHA3-{k}", 0, "", h.hexdigest())
        least = max(size, h.block_size + h.digest_size) + 1
        print(f"SHA3-{k}-bytes {least} x{m[:size].hex()} => {h.block_size} {h.digest_size} x{h.hexdigest()}")
    for k in (128, 256):
        for op in ("SHAKE", "Alternate-SHAKE"):
            line(f"{op}{k}", 0, f" {d}", hashlib.new(f"shake_{k}", m[:size]).hexdigest(d // 8))
    if lib:
        k, e = rng.choice([224, 256, 384, 512]), rng.randrange(5)
        line(f"SHA3-{k}", e, "", sponge(24, 2 * k, m, 8 * size + e, "01", k))
        for k in (128, 256):
            line(f"SHAKE{k}", e % 3, f" {d}", sponge(24, 2 * k, m, 8 * size + e % 3, "1111", d))
            line(f"RawSHAKE{k}", e, f" {d}", sponge(24, 2 * k, m, 8 * size + e, "11", d))
        c, e = 64 * rng.randrange(1, 23), rng.randrange(7)
        line(f"KECCAK {c}", e, f" {d}", sponge(24, c, m, 8 * size + e, "", d))
        line(f"KECCAK {1600 - c} {c}", e, f" {d}", sponge(24, c, m, 8 * size + e, "", d))
        line(f"SPONGE 12 {1600 - c}", e, f" {d}", sponge(12, c, m, 8 * size + e, "", d))
