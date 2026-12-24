#!/usr/bin/env python3
"""Sp80038a.py SEED COUNT: vectors on random inputs from the packages cryptography (AES) and pycryptodome (AES with
other segment sizes, and Blowfish for blocks of 64 bits), from OpenSSL's libcrypto (1-bit CFB) and, for the
appendices, from strings written as Python's integers."""
import ctypes, ctypes.util, os, random, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "convert"))
from Sp80038a import bits, book, both, inputs
from Crypto.Cipher import AES, Blowfish
from Crypto.Util import Counter
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
lib = ctypes.CDLL(ctypes.util.find_library("crypto"))
x, b = lambda s: "x" + s.hex(), lambda v, n: "b" + (format(v, f"0{n}b") if n else "")
whole = lambda s: bits(s.hex(), 8 * len(s))[1:]
show = lambda *args: print(*both(*args))

def cfb1(key, iv, p):
    schedule, out = ctypes.create_string_buffer(256), ctypes.create_string_buffer(len(p))
    lib.AES_set_encrypt_key(key, 8 * len(key), schedule)
    lib.AES_cfb1_encrypt(p, out, ctypes.c_size_t(8 * len(p)), schedule, ctypes.create_string_buffer(iv, 16),
                         ctypes.byref(ctypes.c_int(0)), 1)
    return out.raw

for _ in range(int(sys.argv[2])):
    key, iv = rng.randbytes(rng.choice([16, 24, 32])), rng.randbytes(16)
    aes = lambda mode, p: Cipher(algorithms.AES(key), mode).encryptor().update(p)
    p = rng.randbytes(16 * rng.randrange(1, 5))
    show("ECB", x(key), "", x(p), x(aes(modes.ECB(), p)))
    show("CBC", x(key), x(iv), x(p), x(aes(modes.CBC(iv), p)))
    print(f"nonceIV {x(key)} {x(iv)} => {x(aes(modes.ECB(), iv))}")
    s = rng.randrange(1, 17)
    q = rng.randbytes(s * rng.randrange(1, 40 // s + 2))
    show("CFB", x(key), f"{8 * s} {x(iv)}", x(q), x(AES.new(key, AES.MODE_CFB, iv=iv, segment_size=8 * s).encrypt(q)))
    show("CFB", x(key), f"1 {x(iv)}", x(p[:18]), x(cfb1(key, iv, p[:18])))
    # The last block has any number of bits, and the counter wraps in some of the cases.
    n = rng.choice([1, 127, 128, 129, rng.randrange(1, 512)]) % (8 * len(p)) or 8 * len(p)
    cut = lambda s: bits(s.hex(), n)
    show("OFB", x(key), x(iv), cut(p), cut(AES.new(key, AES.MODE_OFB, iv=iv).encrypt(p)))
    m = rng.randrange(1, 17)
    first = rng.choice([iv, iv[:16 - m] + b"\xff" * m])
    if m == 16:
        show("CTR", x(key), f"128 {x(first)}", cut(p), cut(aes(modes.CTR(first), p)))
    else:
        c = AES.new(key, AES.MODE_CTR, nonce=first[:16 - m], initial_value=first[16 - m:]).encrypt(p)
        show("CTR", x(key), f"{8 * m} {x(first)}", cut(p), cut(c))
    # A counter inside the block. The counter blocks are recovered from the output blocks.
    i = rng.randrange(17 - m)
    ctr = AES.new(key, AES.MODE_CTR, counter=Counter.new(8 * m, iv[:i], iv[i + m:], 256**m - 2))
    T = [whole(AES.new(key, AES.MODE_ECB).decrypt(ctr.encrypt(bytes(16)))) for _ in range(4)]
    print(f"counters b{'0' * 8 * i}{'1' * 8 * m}{'0' * 8 * (16 - i - m)} b{T[0]} 3 =>", 8 * m, *("b" + t for t in T))

    iv, s = iv[:8], rng.randrange(1, 9)
    cipher = lambda v: int.from_bytes(Blowfish.new(key, Blowfish.MODE_ECB).encrypt(v.to_bytes(8)))
    for m, args, q in (("ECB", {}, p[8:]), ("CBC", {"iv": iv}, p[8:]), ("OFB", {"iv": iv}, p[s:]),
                       ("CFB", {"iv": iv, "segment_size": 8 * s}, p[:len(p) // s * s])):
        c = Blowfish.new(key, getattr(Blowfish, "MODE_" + m), **args).encrypt(q)
        table = book(64, cipher, inputs(m, 8 * s, 64, cipher, int.from_bytes(iv), whole(q), whole(c)))
        show(m, table, {"ECB": "", "CFB": f"{8 * s} {x(iv)}"}.get(m, x(iv)), x(q), x(c))

    size, n = rng.randrange(1, 12), rng.randrange(1, 40)
    v, count = rng.getrandbits(n), -(-n // size)
    text = b(v, n)[1:]
    print("partition", size, b(v, n), "=>", count, n - (count - 1) * size, *("b" + text[i:i + size] for i in range(0, n, size)))
    text = rng.choice(["", text, text[:n // size * size]])
    print(f"pad {size} b{text} => b{(text + '1').ljust(len(text) // size * size + size, '0')}")
    m, count = rng.randrange(1, n + 1), rng.randrange(1, 6)
    v |= rng.choice([0, 2**m - 1])
    print(f"increment {b(v, n)} => {b((v + 1) % 2**n, n)}")
    print("counters", m, b(v, n), count, "=>", *(b(v - v % 2**m + (v + j) % 2**m, n) for j in range(count + 1)))
    # The carry passes over the bits outside the mask once they are set to 1.
    mask = rng.randrange(1, 2**n)
    T = [v | rng.choice([0, mask])]
    for _ in range(count):
        T.append(((T[-1] | ~mask) + 1) & mask | T[-1] & ~mask)
    print("counters", b(mask, n), b(T[0], n), count, "=>", mask.bit_count(), *(b(t, n) for t in T))
    m = size // 2
    v, count = rng.getrandbits(size - m), rng.choice([2**m - 1, 2**m, rng.randrange(2**m)])
    print("nonceCounters", size, b(v, size - m), count, "=>",
          *((b(v << m | j, size) for j in range(1, count + 1)) if 1 <= count < 2**m else ["fail"]))
