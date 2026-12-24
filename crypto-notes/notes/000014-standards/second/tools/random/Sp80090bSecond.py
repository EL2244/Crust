#!/usr/bin/env python3
"""Sp80090bSecond.py SEED COUNT: the health tests as programs with counters, the formulas in Python's fractions, and
the conditioning functions from hashlib, hmac and the package cryptography."""
import hashlib, hmac, random, sys
from collections import Counter
from fractions import Fraction as Q
from math import ceil, comb
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.cmac import CMAC
sys.set_int_max_str_digits(0)
rng = random.Random(int(sys.argv[1]))
out = lambda *words: print(*words)
x = lambda s: "x" + bytes(s).hex()
b = lambda s: "b" + "".join(str(int(c)) for c in s)
q = lambda *v: " ".join(f"{Q(a).numerator} {Q(a).denominator}" for a in v)
frac = lambda top=8: Q(rng.randrange(1, 40 * top), 40)
bits = lambda n: [rng.randrange(2) for _ in range(n)]
HASHES = "sha1 sha224 sha256 sha384 sha512 sha512_224 sha512_256 sha3_224 sha3_256 sha3_384 sha3_512".split()

def repetition(C, s):
    signals, A, B = [0], s[0], 1
    for X in s[1:]:
        if X == A:
            B += 1
            signals.append(B >= C)
        else:
            A, B = X, 1
            signals.append(0)
    return signals

def proportion(W, C, s):
    every, match, ends = [], [], []
    for t, X in enumerate(s):
        if t % W == 0:
            A, B = X, 1
            every.append(0); match.append(0)
        else:
            B += X == A
            every.append(B >= C); match.append(X == A and B >= C)
        if t % W == W - 1:
            ends.append(B)
    return every, match, [B >= C for B in ends], [B - 1 >= C for B in ends], [B >= C or W - B >= C for B in ends]

def sticky(n, k, stay):
    s = [rng.randrange(k)]
    while len(s) < n:
        s.append(s[-1] if rng.random() < stay else rng.randrange(k))
    return s

def cbc(key, data):
    return Cipher(algorithms.AES(key), modes.CBC(bytes(16))).encryptor().update(data)

def cipher_df(size, data):
    S = len(data).to_bytes(4) + size.to_bytes(4) + data + b"\x80"
    S += bytes(-len(S) % 16)
    temp = b"".join(cbc(bytes(range(size)), i.to_bytes(4) + bytes(12) + S)[-16:] for i in range(3))
    return cbc(temp[:size], temp[size:size + 16] + bytes(16))[:size]

pmf = lambda n, p, j: comb(n, j) * p ** j * (1 - p) ** (n - j)
swap = lambda s: bytes(int(f"{c:08b}"[::-1], 2) for c in s)

for _ in range(int(sys.argv[2])):
    lo, hi = rng.randrange(6), rng.randrange(6)
    out("interval", lo, hi, "=>", *range(lo, hi + 1))
    sizes = [rng.choice([999, 1000, 1001, 499000, 499500, 500000]) for _ in range(rng.randrange(1, 5))]
    out("EnoughSamples", *sizes, "=>", b([min(sizes) >= 1000 and sum(sizes) >= 10 ** 6]))
    e, last = [rng.random() < .8 for _ in range(4)], rng.choice([[], [0], [1]])
    out("Permits", b(e), b(last), "=>", b([all(e + last)]), "b1")
    n, H = rng.randrange(1, 9), [frac() for _ in range(3)]
    out("initialEstimate", n, q(*H[:2]), "=>", q(min(H[:2])))
    out("initialEstimate", n, q(*H[:2], H[2] / 8), "=>", q(min(*H[:2], n * H[2] / 8)))
    for third in H[2], 2 * min(H[:2]), 2 * min(H[:2]) + Q(1, 99):
        out("restartEstimate", q(*H[:2], third), "=>", "fail" if min(H[:2]) < third / 2 else q(min(*H[:2], third)))
    r, c = rng.randrange(1, 9), rng.randrange(1, 9)
    M = [sticky(c, 5, .3) for _ in range(r)]
    out("datasets", r, c, x(sum(M, [])), "=>", x(sum(M, [])), x(sum(map(list, zip(*M)), [])),
        max(max(Counter(line).values()) for line in M + list(zip(*M))))
    trials, p = rng.randrange(40), Q(rng.randrange(41), 40)
    j = rng.randrange(trials + 1)
    out("binomial", trials, j, q(p), "=>", q(pmf(trials, p, j), sum(pmf(trials, p, i) for i in range(j, trials + 1))))
    cdf = [sum(pmf(trials, p, i) for i in range(k + 1)) for k in range(trials + 1)]
    for beta in cdf[j], cdf[j] + Q(1, 10 ** 99), Q(rng.randrange(100), 99):
        out("CRITBINOM", trials, q(p, beta), "=>", next((k for k, v in enumerate(cdf) if v >= beta), trials + 1))
    S, more = [bits(n) for _ in range(rng.randrange(1, 9))], bits(rng.randrange(9))
    out("conditionerInput", n, b(more), *map(b, S), "=>", b(sum(S, []) + more), n * len(S))
    out("bitstring", n, 1, *map(b, S), "=>", n * len(S), n * len(S), b(sum(S, [])[:40]))
    out("h_in", n, q(H[0]), "=>", q(n * H[0]))
    X = bits(rng.randrange(40))
    out("regroup", b(X), "=>", b(sum((X[i:i + 8][::-1] for i in range(0, len(X), 8)), [])))

    i, data = rng.randrange(11), rng.randbytes(rng.randrange(300))
    key = rng.randbytes(rng.choice([16, 64, 72, 104, 128, 136, 144, rng.randrange(200)]))
    size = 8 * hashlib.new(HASHES[i]).digest_size
    df = lambda prefix, data: hashlib.new(HASHES[i], prefix + data).digest()
    for reading, f in (0, swap if i > 6 else bytes), (1, bytes):
        out("condition", 1, reading, i, x(f(key)), x(f(data)), "=>", size, size, x(f(hmac.digest(key, data, HASHES[i]))))
        out("condition", 4, reading, i, x(f(data)), "=>", size, size, x(f(df(b"", data))))
        out("condition", 5, reading, i, x(f(data)), "=>", size, size, x(f(df(f(b"\x01" + size.to_bytes(4)), data))))
    B = hashlib.new(HASHES[i]).block_size
    for kind, head, limit in (1, x(key), 2 ** B - 8 * B), (4, "", 2 ** B), (5, "", 2 ** B - 40):
        out("Takes", kind, 0, i, head, limit - 1, "=> b1")
        out("Takes", kind, 0, i, head, limit, "=> b0")
    key = rng.randbytes(rng.choice([16, 24, 32]))
    mac = CMAC(algorithms.AES(key)); mac.update(data); mac = mac.finalize()
    out("condition", 2, x(key), x(data), "=>", 128, 128, x(mac))
    m = rng.randrange(17)
    out("truncated", 2, x(key), x(data), 8 * m, "=>", x(mac[:m]))
    out("truncated", 2, x(key), x(data), 129, "=> fail")
    whole = data[:len(data) // 16 * 16]
    out("condition", 3, x(key), x(whole), "=>", 128, 128, x((bytes(16) + cbc(key, whole))[-16:]))
    out("condition", 3, x(key), x(whole + bytes(8)), "=> fail")
    out("condition", 6, 8 * len(key), x(data), "=>", 8 * len(key), 8 * len(key), x(cipher_df(len(key), data)))
    out("condition", 6, 8 * len(key), b(bits(8 * m + 4)), "=> fail")
    out("truncatedEntropy", 128, m, q(H[0]), "=>", q(H[0] * m / 128))
    out("nonVettedEntropy", n, q(H[0], H[1] / 7), "=>", q(min(H[0], Q(999, 1000) * n, H[1] / 7 * n)))
    h1 = hashlib.sha256(data).digest()[:8]
    out("F", x(data), "=>", x(hashlib.sha256(h1 + h1).digest()[:16]))
    data = rng.randbytes(125)
    out("f", x(data), "=>", "b" + f"{int(hashlib.sha1(data).hexdigest(), 16):0160b}01")

    a = rng.choice([20, 30, 40, frac(40)])
    out("RepetitionCount.cutoff", q(a, H[0]), "=>", 1 + ceil(a / H[0]), ceil(100 / H[0]))
    s, C = sticky(rng.randrange(1, 60), rng.choice([2, 3, 256]), .6), rng.randrange(7)
    out("RepetitionCount", C, x(s), "=>", b(repetition(C, s)))
    W = rng.randrange(2, 12)
    C = rng.randrange(W + 2)
    out("AdaptiveProportion", W, C, x(s), "=>", *map(b, proportion(W, C, s)))
    R = rng.randrange(2, 9)
    out("Pass", R, W, C, x(s), "=>", b([not any(repetition(R, s) + proportion(W, C, s)[0])]), "b0")
    contribution = [rng.randrange(4) for _ in range(n)]
    place = sorted(rng.sample(range(n), n), key=lambda a: -contribution[a])
    X, m = bits(n), rng.randrange(n + 2)
    for place in place, rng.sample(range(n), n), [place[0]] * n:
        ranks = len(set(place)) == n and all(contribution[u] >= contribution[v] for u, v in zip(place, place[1:]))
        out("reduce", m, b(X), *place, *contribution, "=>", b([ranks]), b(X[a] for a in place[:m]) if m <= n else "fail")

# Windows of the sizes in the text, with counts around a cutoff of Table 2.
for W, C, k in (1024, 589, 2), (512, 13, 256), (512, 311, 3):
    s = []
    for count in C - 1, C, C + 1, W - C, W - C + 1:
        rest = [0] * (count - 1) + [rng.randrange(1, k) for _ in range(W - count)]
        rng.shuffle(rest)
        s += [0] + rest
    out("AdaptiveProportion", W, C, x(s), "=>", *map(b, proportion(W, C, s)))

# The start-up tests on 1023 and 1024 samples, and with a failure at the last.
s = [t % 7 for t in range(1024)]
out("Pass", 3, 512, 90, x(s[:-1]), "=> b1 b0")
out("Pass", 3, 512, 90, x(s), "=> b1 b1")
out("Pass", 3, 512, 90, x(s[:-3] + [9, 9, 9]), "=> b0 b0")

# The sanity check, with the least count that fails and the one below it, in a row or in a column.
k = rng.choice([2, 4, 8])
p, limit = Q(1, k), 1000
tail = pmf(1000, p, limit)
while tail < Q(5, 10 ** 6):
    limit -= 1
    tail += pmf(1000, p, limit)
for a, c in (limit, 0), (limit + 1, limit), (0, limit + 1), (7, limit):
    out("SanityCheck", k, a, c, q(p), "=>", max(a, c), b([max(a, c) > limit]))
