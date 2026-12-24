#!/usr/bin/env python3
"""Sp80038aSecond.py SEED COUNT: vectors on random inputs from OpenSSL's libcrypto (CBC, 1-bit CFB), from PyCryptodome
if it is installed (CFB on whole bytes, counters), and otherwise from strings written as Python's integers."""
import random, subprocess, sys
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
try:
    from Crypto.Cipher import AES
    from Crypto.Util import Counter
except ImportError:
    AES = None
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
x, bits = lambda s: "x" + s.hex(), lambda v, n: "b" + (format(v, f"0{n}b") if n else "")
join = lambda X, s: "b" + "".join(format(v, f"0{s}b") for v in X)

def both(op, k, inverse, head, p, c):
    print(f"second.{op}-Encrypt {k} {head} {p} => {c}\nsecond.{op}-Decrypt {inverse} {head} {c} => {p}")

def small(a, b):
    """The cipher on blocks of b bits in Run/Sp80038aSecond.lean."""
    return lambda v: (a * int(format((a * v + 1) % 2**b, f"0{b}b")[::-1], 2) + 1) % 2**b

def cfb(f, b, s, register, P):
    """The description in words: shift the input block by s positions, and replace its last s bits."""
    for p in P:
        c = p ^ f(register) >> b - s
        register = (register << s) % 2**b | c
        yield c

def increment(mask, v):
    """The carry passes over the bits outside the mask if they are all 1."""
    return ((v | ~mask) + 1) & mask | v & ~mask

for _ in range(int(sys.argv[2])):
    key, iv = rng.randbytes(rng.choice([16, 24, 32])), rng.randbytes(16)
    ecb = lambda: Cipher(algorithms.AES(key), modes.ECB())
    aes = lambda v: int.from_bytes(ecb().encryptor().update(v.to_bytes(16)))
    p = rng.randbytes(16 * rng.randrange(1, 5))
    both("CBC", x(key), x(key), x(iv), x(p), x(Cipher(algorithms.AES(key), modes.CBC(iv)).encryptor().update(p)))
    p = rng.randbytes(rng.randrange(1, 24))
    c = subprocess.check_output(["openssl", "enc", f"-aes-{8 * len(key)}-cfb1", "-K", key.hex(), "-iv", iv.hex()], input=p)
    both("CFB", x(key), x(key), f"1 {x(iv)}", x(p), x(c))
    s, n = rng.randrange(1, 129), rng.randrange(1, 9)
    P = [rng.getrandbits(s) for _ in range(n)]
    both("CFB", x(key), x(key), f"{s} {x(iv)}", join(P, s), join(cfb(aes, 128, s, int.from_bytes(iv), P), s))
    if AES:
        s = rng.randrange(1, 17)
        p = rng.randbytes(s * n)
        both("CFB", x(key), x(key), f"{8 * s} {x(iv)}", x(p),
             x(AES.new(key, AES.MODE_CFB, iv=iv, segment_size=8 * s).encrypt(p)))
        # The counter blocks are recovered from the output blocks. The counter does not wrap, which PyCryptodome refuses.
        blocks = lambda cipher, n: [x(ecb().decryptor().update(cipher.encrypt(bytes(16)))) for _ in range(n)]
        T = blocks(AES.new(key, AES.MODE_CTR, nonce=iv[:8], initial_value=1), n)
        print(f"second.nonceCounters 128 {n} {x(iv[:8])} =>", *T)
        m = rng.randrange(1, 17)
        i = rng.randrange(17 - m)
        first = min(int.from_bytes(iv[i:i + m]) | rng.choice([0, 0xfffe]) % 256**m, 256**m - n - 1)
        counter = Counter.new(8 * m, prefix=iv[:i], suffix=iv[i + m:], initial_value=first)
        T, mask = blocks(AES.new(key, AES.MODE_CTR, counter=counter), n + 1), bytes(i) + b"\xff" * m + bytes(16 - i - m)
        print(f"second.counters {x(mask)} {n + 1} {T[0]} =>", *T)
        print(f"second.nextInitial {x(mask)}", *T[:-1], "=>", T[-1])

    b = rng.randrange(1, 20)
    a, register, s = rng.getrandbits(b) | 1, rng.getrandbits(b), rng.randrange(1, b + 1)
    P = [rng.getrandbits(s) for _ in range(n)]
    both("CFB", a, a, f"{s} {bits(register, b)}", join(P, s), join(cfb(small(a, b), b, s, register, P), s))
    P, C = [rng.getrandbits(b) for _ in range(n)], [register]
    for p in P:
        C.append(small(a, b)(p ^ C[-1]))
    both("CBC", a, pow(a, -1, 2**b), bits(register, b), join(P, b), join(C[1:], b))
    mask = rng.randrange(1, 2**b)
    T = [register | rng.choice([0, mask & mask - 1])]
    for _ in range(n):
        T.append(increment(mask, T[-1]))
    print(f"second.counters {bits(mask, b)} {n + 1} {bits(T[0], b)} =>", *(bits(t, b) for t in T))
    print(f"second.nextInitial {bits(mask, b)}", *(bits(t, b) for t in T[:-1]), "=>", bits(T[-1], b))
    print(f"second.increment {bits(T[0], b)} => {bits((T[0] + 1) % 2**b, b)}")
    print(f"second.least {b} {s} =>", *range(b - s, b))
    m = b // 2
    N = rng.getrandbits(b - m)
    print(f"second.nonceCounters {b} {n} {bits(N, b - m)} =>",
          *([bits(N << m | j, b) for j in range(1, n + 1)] if n < 2**m else ["fail"]))
