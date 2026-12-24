#!/usr/bin/env python3
"""Rfc10032.py SEED COUNT: vectors on random inputs of any bit length and for degrees that no library has. Each
instance of a parallel mode is run by itself on its share of the input. A string is a Python string of bits, and a
block an integer whose most significant bit is the first."""
import hashlib, hmac, random, sys
from functools import reduce
from operator import xor
rng = random.Random(int(sys.argv[1]))
bits = lambda v, n: format(v, f"0{n}b") if n else ""
rand = lambda n: bits(rng.getrandbits(n), n)
b = lambda s: "b" + s
v = lambda s: b(s) if len(s) % 8 else "x" + "".join(f"{int(s[i:i + 8], 2):02x}" for i in range(0, len(s), 8))
x = lambda n: f"x{n:032x}"
show = lambda op, args, out: print("aegis-" + op, *args, "=>", *out)
split = lambda s, n: [s[i:i + n] for i in range(0, len(s) - n + 1, n)]
pad = lambda s, n: s + "0" * (-len(s) % n)
le64 = lambda n: int.from_bytes(n.to_bytes(8, "little"))

double = lambda a: (a << 1) ^ (a >> 7) * 0x11b
power = [1]
while len(power) < 255:
    power.append(power[-1] ^ double(power[-1]))
inverse = {0: 0} | {power[i]: power[-i] for i in range(255)}
sbox = [reduce(xor, ((inverse[a] * 0x101 << k) >> 8 & 255 for k in range(5)), 0x63) for a in range(256)]
def aes(block, rk):
    s = [sbox[c] for c in block.to_bytes(16)]
    s = [s[(i + 4 * (i % 4)) % 16] for i in range(16)]
    at = lambda i, k: s[i - i % 4 + (i + k) % 4]
    return int.from_bytes(bytes(double(at(i, 0) ^ at(i, 1)) ^ at(i, 1) ^ at(i, 2) ^ at(i, 3) for i in range(16))) ^ rk

fib = [0, 1]
while len(fib) < 32:
    fib.append((fib[-1] + fib[-2]) % 256)
C0, C1 = int.from_bytes(fib[:16]), int.from_bytes(fib[16:])

class Instance:
    """One state of 8 blocks that absorbs two at a time, or of 6 blocks that absorbs one."""
    def __init__(s, key, nonce, ctx):
        s.wide = len(key) == 128
        k, n = ([int(w, 2) for w in split(w, 128)] for w in (key, nonce))
        if s.wide:
            k, n = k[0], n[0]
            s.S, steps = [k ^ n, C1, C0, C1, k ^ n, k ^ C0, k ^ C1, k ^ C0], [[n, k]] * 10
        else:
            s.S = [k[0] ^ n[0], k[1] ^ n[1], C1, C0, k[0] ^ C0, k[1] ^ C1]
            steps = [[k[0]], [k[1]], [k[0] ^ n[0]], [k[1] ^ n[1]]] * 4
        for m in steps:
            s.S[3] ^= ctx; s.S[-1] ^= ctx
            s.update(m)
    def update(s, m):
        s.S = [aes(s.S[j - 1], s.S[j] ^ dict(zip((0, 4), m)).get(j, 0)) for j in range(len(s.S))]
    def z(s):
        S = s.S
        return [S[1] ^ S[6] ^ S[2] & S[3], S[2] ^ S[5] ^ S[6] & S[7]] if s.wide else [S[1] ^ S[4] ^ S[5] ^ S[2] & S[3]]
    def finalize(s, t, a, m):
        u = s.S[2 if s.wide else 3] ^ (le64(a) << 64 | le64(m))
        for _ in range(7):
            s.update([u] * (1 + s.wide))
        half = len(s.S) // 2
        return reduce(xor, s.S[:7]) if t == 128 else reduce(xor, s.S[:half]) << 128 | reduce(xor, s.S[half:])

class Mode:
    def __init__(s, D, key, nonce):
        s.V = [Instance(key, nonce, (i << 8 | D - 1) << 112) for i in range(D)]
        s.D, s.R = D, 32768 // len(key) * D
    def blocks(s):
        return [x(i.S[j]) for j in range(len(s.V[0].S)) for i in s.V]
    def absorb(s, data):
        """The key stream that each block meets."""
        stream = ""
        for block in split(pad(data, s.R), s.R):
            stream += "".join(bits(z, 128) for half in zip(*(i.z() for i in s.V)) for z in half)
            for i, lane in enumerate(s.V):
                lane.update([int(w, 2) for w in split(block, 128)[i::s.D]])
        return stream
    def finalize(s, t, a, m):
        return bits(reduce(xor, (i.finalize(t, a, m) for i in s.V)), t)
    def encrypt(s, t, msg, ad):
        s.absorb(ad)
        return "".join("01"[p != z] for p, z in zip(msg, s.absorb(msg))), s.finalize(t, len(ad), len(msg))
    def mac(s, t, data):
        s.absorb(data)
        first, tags = s.V[0], [bits(i.finalize(t, len(data), t), t) for i in s.V]
        if s.D == 1:
            return tags[0] * (first.wide and t == 128), tags[0]
        tags = "".join(tags[0 if first.wide and t == 128 else 1:])
        for w in split(tags, s.R // s.D):
            first.update([int(u, 2) for u in split(w, 128)])
        return tags, bits(first.finalize(t, s.D, t), t)

string = lambda w: bits(int.from_bytes(w), 8 * len(w))
flip = lambda s, i: s[:i] + "10"[int(s[i])] + s[i + 1:]
length = lambda r: rng.choice([0, 1, 8, r // 2, r // 2 + 1, r - 1, r, r + 1, 2 * r, rng.randrange(3 * r)])
for turn in range(int(sys.argv[2])):
    n, r = rng.randrange(20), rng.randrange(1, 9)
    s, t, i = rand(n), rand(n), rng.randrange(n + 1)
    show("and", [b(s), b(t)], [b("".join(map(min, s, t)))])
    show("ZeroPad", [b(s), r], [b(pad(s, r))])
    show("Split", [b(s), r], map(b, split(s, r)))
    show("Truncate", [b(s), i], [b(s[:i])])
    show("Tail", [b(s), i], [b(s[n - i:])])
    show("CtEq", [b(s), b(s)], ["b1"])
    show("CtEq", [b(s + "0" + t), b(s + "1" + t)], ["b0"])
    i, w, rk = rng.getrandbits(64), rng.getrandbits(128), rng.getrandbits(128)
    show("LE64", [i], [v(bits(le64(i), 64))])
    show("Byte", [i % 256], [b(bits(i % 256, 8))])
    show("AESRound", [x(w), x(rk)], [x(aes(w, rk))])
    k, D, t = (128, 256)[turn % 2], (0, 1, 2, 3, 4, 5)[turn // 2 % 6], rng.choice([128, 256])
    key, nonce = rand(k), rand(k)
    new = lambda nonce=nonce: Mode(max(D, 1), key, nonce)
    state, R = new(), new().R
    show("Init", [k, D, v(key), v(nonce)], state.blocks())
    before, M = state.blocks(), rand(R)
    state.absorb(M)
    show("Update", [k, D, *map(v, split(M, 128 * state.D)), *before], state.blocks())
    state, xn = new(), rand(rng.randrange(1, R))
    cn = "".join("01"[p != z] for p, z in zip(xn, state.absorb(xn)))
    show("DecPartial", [k, D, v(key), v(nonce), v(cn)], [v(xn), *state.blocks()])
    for t in 128, 256:
        a, m = rng.getrandbits(64), rng.getrandbits(64)
        show("Finalize", [k, D, t, v(key), v(nonce), a, m], [v(new().finalize(t, a, m))])
        msg, ad = rand(length(R)), rand(length(R))
        ct, tag = new().encrypt(t, msg, ad)
        show("Encrypt", [k, D, t, v(msg), v(ad), v(key), v(nonce)], [v(ct), v(tag)])
        show("Decrypt", [k, D, t, v(ct), v(tag), v(ad), v(key), v(nonce)], [v(msg)])
        for c, g, a in (ct, flip(tag, rng.randrange(t)), ad), (ct + "0", tag, ad), (ct, tag, ad + "0"):
            show("Decrypt", [k, D, t, v(c), v(g), v(a), v(key), v(nonce)], ["fail"])
        tags, tag = new().mac(t, ad)
        show("Mac", [k, D, t, v(ad), v(key), v(nonce)], [v(tag)])
        if D:
            show("tags", [k, D, t, v(ad), v(key), v(nonce)], [v(tags)])
    for data in map(rand, (R - 1, R + 1)):
        show("Mac", [k, D, t, v(data), v(key), v(nonce)], [v(new().mac(t, data)[1])])
    # 9.1.2: the number, the variant, the length of the tag, the hash function, and whether the key is derived
    id, k2, D2, t2, H, derived = [(200, 128, 1, 128, "sha256", 0), (201, 256, 2, 256, "sha512", 0),
                                  (202, 128, 1, 128, "sha256", 1), (203, 256, 2, 256, "sha1", 1)][turn % 4]
    K, N, P, A = (rng.randbytes(m) for m in (k2 // 8, k2 // 8, rng.randrange(70), rng.randrange(70)))
    prk = hmac.digest(b"", K, H)
    T1 = hmac.digest(prk, A + b"\1", H)
    K2, A2 = ((T1 + hmac.digest(prk, T1 + A + b"\2", H))[:k2 // 8], b"") if derived else (K, hashlib.new(H, A).digest())
    C = v("".join(Mode(D2, *map(string, (K2, N))).encrypt(t2, string(P), string(A2))))
    K, N, P, other, A = (v(string(w)) for w in (K, N, P, A + b"\0", A))
    print("aead-encrypt", id, K, N, P, A, "=>", C)
    print("aead-decrypt", id, K, N, A, C, "=>", P)
    print("aead-decrypt", id, K, N, other, C, "=> fail")
    n = length(R)
    show("Stream", [k, D, n, v(key), v(nonce)], [v(new().absorb("0" * n)[:n])])
    show("Stream", [k, D, n, v(key)], [v(new("0" * k).absorb("0" * n)[:n])])
