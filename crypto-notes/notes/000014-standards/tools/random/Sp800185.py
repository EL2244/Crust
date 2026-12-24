#!/usr/bin/env python3
"""Sp800185.py SEED COUNT: vectors on random inputs from Python's own operations on numbers and strings, from
hashlib and, if they are installed, PyCryptodome (cSHAKE, KMAC, TupleHash and Keccak) and OpenSSL 3 (KMACXOF)."""
import hashlib, random, shutil, subprocess, sys
rng = random.Random(int(sys.argv[1]))  # Python's Mersenne Twister
try:
    from Crypto.Hash import cSHAKE128, cSHAKE256, KMAC128, KMAC256, TupleHash128, TupleHash256
    from Crypto.Hash.keccak import _raw_keccak_lib as lib
    from Crypto.Util._raw_api import VoidPointer, c_size_t, c_ubyte, c_uint8_ptr, create_string_buffer, get_raw_buffer
except ImportError:
    cSHAKE128 = None

bits = lambda x: "".join(f"{b:08b}"[::-1] for b in x)
string = lambda x: f"x{x.hex()} {8 * len(x)}"
digits = lambda x: x.to_bytes(max(1, (x.bit_length() + 7) // 8), "big")
left = lambda x: bits(bytes([len(digits(x))]) + digits(x))
right = lambda x: bits(digits(x) + bytes([len(digits(x))]))
randbits = lambda n: bits(rng.randbytes(n))[:n]

def run(command, data):
    return shutil.which(command[0]) and subprocess.run(command, input=data, capture_output=True)

# The functions on strings of any number of bits, written from the text on PyCryptodome's Keccak.
def keccak(k, M, d):
    """KECCAK[2k](M, d). A first bit of padding that ends a byte is absorbed with the message."""
    M += "1"
    n, state, out = len(M) // 8, VoidPointer(), create_string_buffer(d // 8 + 1)
    assert lib.keccak_init(state.address_of(), c_size_t(k // 4), c_ubyte(24)) == 0
    assert lib.keccak_absorb(state.get(), c_uint8_ptr(pack(M)[:n]), c_size_t(n)) == 0
    assert lib.keccak_squeeze(state.get(), out, c_size_t(d // 8 + 1), c_ubyte(int("0" + M[8 * n:][::-1], 2))) == 0
    return bits(get_raw_buffer(out))[:d]

pack = lambda X: int("0" + X[::-1], 2).to_bytes((len(X) + 7) // 8, "little")
given = lambda *strings: " ".join(f"x{pack(X).hex()} {len(X)}" for X in strings)
encode = lambda S: left(len(S)) + S
bytepad = lambda X, w: left(w) + X + "0" * (-len(left(w) + X) % (8 * w))
cshake = lambda k, X, L, N, S: keccak(k, bytepad(encode(N) + encode(S), 200 - k // 4) + X + "00" if N + S else X + "1111", L)
kmac = lambda k, K, X, e, L, S: cshake(k, bytepad(encode(K), 200 - k // 4) + X + right(e), L, bits(b"KMAC"), S)
tuple_hash = lambda k, X, e, L, S: cshake(k, "".join(map(encode, X)) + right(e), L, bits(b"TupleHash"), S)

def parallel_hash(k, X, B, e, L, S):
    z = [cshake(k, X[i:i + 8 * B], 2 * k, "", "") for i in range(0, len(X), 8 * B)]
    return cshake(k, left(B) + "".join(z) + right(len(z)) + right(e), L, bits(b"ParallelHash"), S)

def on_bits(k):
    K, X, N, S, L, B = *(randbits(rng.randrange(300)) for _ in range(4)), rng.randrange(300), rng.randrange(1, 9)
    T, line = [K, "", X, N][:rng.randrange(5)], lambda op, args, out: print(f"{op}{k} {L} {args} => x{pack(out).hex()}")
    line("cSHAKE", given(X, N, S), cshake(k, X, L, N, S))
    for xof, e in ("", L), ("XOF", 0):
        line("KMAC" + xof, given(K, X, S), kmac(k, K, X, e, L, S))
        line("TupleHash" + xof, given(S, *T), tuple_hash(k, T, e, L, S))
        # A last block shorter than a byte, one of any length, and the largest B.
        for Y, b in (randbits(8 * B * rng.randrange(3) + rng.randrange(1, 8)), B), (X, B), (X, 2 ** 2040 - 1):
            line("ParallelHash" + xof, f"{b} {given(Y, S)}", parallel_hash(k, Y, b, e, L, S))
    R, extra = rng.getrandbits(rng.randrange(300)) + 1, rng.randrange(3)
    L = (R - 1).bit_length() + 128 + extra
    print(f"hashIntoRange-KMAC{k} {R} {extra} {given(K, X, S)} => {int(kmac(k, K, X, L, L, S), 2) % R}")

for i in range(257):
    print(f"enc8 {i} =>", f"b{bits([i])}" if i < 256 else "fail")
    print(f"ascii x41{i % 256:02x} =>", f"b{bits([65, i % 256])}" if i % 256 < 128 else "fail")
for x in [0, 1, 255, 256, 65535, 65536, 2 ** 2032 - 1, 2 ** 2032, 2 ** 2040 - 1]:
    print(f"left_encode {x} => b{left(x)}\nright_encode {x} => b{right(x)}")
print(f"left_encode {2 ** 2040} => fail\nright_encode {2 ** 2040} => fail\nbytepad b 0 => fail\nbytepad b {2 ** 2040} => fail")
print(f"bytepad b 4096 => b{left(4096):0<{8 * 4096}}")
for R in [*range(1, 20), 2 ** 255 - 19, 2 ** 256, 2 ** 256 + 1]:
    print(f"ceilLg {R} => {(R - 1).bit_length()}")
for a in range(6):
    for b in range(6):
        print(f"substring b1101 {a} {b} => b{'1101'[a:b]}")
for k in (128, 256):
    for name, args in (("KMAC", "x 0 x 0 x 0"), ("TupleHash", "x 0"), ("ParallelHash", "1 x 0 x 0")):
        print(f"{name}{k} {2 ** 2040} {args} => fail\n{name}{k} 0 {args} => x\n{name}XOF{k} 0 {args} => x")
    for name in ("ParallelHash", "ParallelHashXOF"):
        print(f"{name}{k} 8 0 x 0 x 0 => fail\n{name}{k} 8 {2 ** 2040} x 0 x 0 => fail")

for _ in range(int(sys.argv[2])):
    x, X, w = rng.getrandbits(rng.randrange(2040)), randbits(rng.randrange(300)), rng.choice([1, 2, 136, 168, rng.randrange(1, 400)])
    print(f"left_encode {x} => b{left(x)}\nright_encode {x} => b{right(x)}\nencode_string b{X} => b{left(len(X))}{X}")
    print(f"bytepad b{X} {w} => b{left(w) + X + '0' * (-len(left(w) + X) % (8 * w))}")
    a, b = rng.randrange(310), rng.randrange(310)
    print(f"substring b{X} {a} {b} => b{X[a:b]}\nbits_to_integer b{X} => {int('0' + X, 2)}")
    M, R, extra = rng.randbytes(9), rng.getrandbits(rng.randrange(300)) + 1, rng.randrange(3)
    for more in (0, extra):
        Z = bits(hashlib.shake_128(M).digest(60))[:(R - 1).bit_length() + 128 + more]
        print(f"hashIntoRange {R} b{bits(M)}{f' {more}' * (more > 0)} => {int(Z, 2) % R}")
    for k, rate in (128, 168), (256, 136):
        size = lambda: rng.choice([0, rng.randrange(40), rng.randrange(400), rate * rng.randrange(1, 3) + rng.randrange(-12, 2)])
        M, S, K, L = rng.randbytes(size()), rng.randbytes(size()), rng.randbytes(size() + k // 8), size() + 8
        print(f"cSHAKE{k} {8 * L} {string(M)} x 0 x 0 => x{hashlib.new(f'shake_{k}', M).hexdigest(L)}")
        options = [f"-macopt={o}" for o in (f"hexkey:{K.hex()}", f"hexcustom:{S.hex()}", f"size:{L}", "xof:1")]
        if (done := run(["openssl", "mac", *options, f"KMAC{k}"], M)) and done.returncode == 0:
            print(f"KMACXOF{k} {8 * L} {string(K)} {string(M)} {string(S)} => x{done.stdout.decode().strip()}")
        if cSHAKE128:
            on_bits(k)
            c, m, t = (cSHAKE128, KMAC128, TupleHash128) if k == 128 else (cSHAKE256, KMAC256, TupleHash256)
            N, T = rng.randbytes(size() + 1), [rng.randbytes(size()) for _ in range(rng.randrange(4))]
            print(f"cSHAKE{k} {8 * L} {string(M)} x 0 {string(S)} => x{c.new(M, S).read(L).hex()}")
            print(f"cSHAKE{k} {8 * L} {string(M)} {string(N)} {string(S)} => x{c._new(M, S, N).read(L).hex()}")
            print(f"KMAC{k} {8 * L} {string(K)} {string(M)} {string(S)} => x{m.new(key=K, data=M, mac_len=L, custom=S).hexdigest()}")
            print(f"TupleHash{k} {8 * L}", *map(string, [S, *T]), f"=> x{t.new(digest_bytes=L, custom=S).update(*T).hexdigest()}")
