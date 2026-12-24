#!/usr/bin/env python3
"""Rfc8645Second.py SEED COUNT: vectors on random inputs. With one section, the modes without a master key are
compared with CTR and GCM from the package cryptography. The rest is computed
here, step by step on strings of the characters 0 and 1, from that package's AES and HKDF-Expand and from the
runner's permutation for other block sizes."""
import random, sys
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.hkdf import HKDFExpand
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
vec = lambda v, n: format(v % 2**n, f"0{n}b") if n else ""
num = lambda s: int("0" + s, 2)
octets = lambda s: num(s).to_bytes(len(s) // 8)
show = lambda s: "b" + s if len(s) % 8 else "x" + octets(s).hex()
xor = lambda a, b: vec(num(a) ^ num(b[:len(a)]), len(a))
cut = lambda s, n: [s[i:i + n] for i in range(0, len(s), n)]
ceil = lambda a, b: -(-a // b)
draw = lambda n: vec(rng.getrandbits(n), n)
expand = lambda H, K, label, L: HKDFExpand(H(), L, label).derive(K)

def E(n, K, X):
    if n == 0:
        return vec(int.from_bytes(Cipher(algorithms.AES(octets(K)), modes.ECB()).encryptor().update(octets(X))), 128)
    a, b = num(K) % (2**n - 1), num(K)**2 // 32
    y = vec(num(X) + a, n)
    return vec((num(y[3:] + y[:3]) ^ b) + a, n)

def acpkm(n, K):
    D = cut("".join(vec(i, 8) for i in range(128, 256)), n or 128)
    return "".join(E(n, K, d) for d in D[:ceil(len(K), n or 128)])[:len(K)]

def chain(n, K, l):
    keys = [K]
    while len(keys) < l:
        keys.append(acpkm(n, keys[-1]))
    return keys

def ctr(n, keys, N, c, block, X):
    out = ""
    for section, key in zip(cut(X, N), keys):
        for part in cut(section, len(block)):
            out += xor(part, E(n, key, block))
            block = block[:-c] + vec(num(block[-c:]) + 1, c)
    return out

def master(n, K, T, d, l):
    half = (n or 128) // 2
    return cut(ctr(n, chain(n, K, ceil(d * l, T)), T, half, "1" * half + "0" * half, "0" * (d * l)), d)

def times(X, Y):
    n = len(X)
    R, Z, V = num({128: "11100001", 256: "10100100001"}[n].ljust(n, "0")), 0, num(Y)
    for bit in X:
        Z ^= V * int(bit)
        V = V >> 1 ^ R * (V & 1)
    return vec(Z, n)

def gcm(n, K1, keys, N, c, t, ICN, P, A):
    w = n or 128
    C, H, S = ctr(n, keys, N, c, ICN + vec(2, c), P), E(n, K1, "0" * w), "0" * w
    for X in cut(A, w) + cut(C, w) + [vec(len(A), w // 2) + vec(len(C), w // 2)]:
        S = times(xor(S, X.ljust(w, "0")), H)
    return C, xor(E(n, K1, ICN + vec(1, c)), S)[:t]

def chained(n, keys, N, C, P, mode):
    out = ""
    for section, key in zip(cut(P, N), keys):
        for part in cut(section, len(C)):
            C = E(n, key, xor(part, C)) if mode == "CBC" else xor(part, E(n, key, C))
            out += C
    return out

def omac(n, k, keys, N, M):
    w = n or 128
    *blocks, last = cut(M, w)
    SK = keys[-1][k:]
    if len(last) < w:
        SK, last = xor(SK[1:] + "0", vec({64: 27, 128: 135, 256: 1061}[w] * int(SK[0]), w)), (last + "1").ljust(w, "0")
    return chained(n, [K[:k] for K in keys], N, "0" * w, "".join(blocks) + xor(last, SK), "CBC")[-w:]

for _ in range(int(sys.argv[2])):
    n = rng.choice([0, 0, 64, 128, 256, 256, 16 * rng.randrange(4, 33)])
    w, k = n or 128, rng.choice([128, 192, 256]) if n == 0 else 8 * rng.randrange(16, 65)
    K, N, m = draw(k), w * rng.randrange(1, 4), rng.choice([1, w - 1, w, w + 1, 4 * w, rng.randrange(1, 7 * w)])
    P, A, IV, l, head = draw(m), draw(rng.randrange(2 * w + 2)), draw(w), ceil(m, N), f"{n} {show(K)}"
    t = rng.randrange(1, 6)
    print(f"ExtParallelC {head} {t} 1 {t} =>", *(show(cut("".join(E(n, K, vec(j, w)) for j in range(50)), k)[i]) for i in (0, t - 1)))
    S, J = K, ceil(k, w)
    for _ in range(t - 1):
        S = "".join(E(n, S, vec(j, w)) for j in range(J, 2 * J))[:k]
    print(f"ExtSerialC {head} {t} =>", show("".join(E(n, S, vec(j, w)) for j in range(J))[:k]))
    c = 8 * rng.randrange(4, 3 * w // 32 + 1)
    print(f"CTR-ACPKM {head} {N} {c} {show(IV[c:])} {show(P)} =>", show(ctr(n, chain(n, K, l), N, c, IV[c:] + "0" * c, P)))
    print(f"GCTR {head} {N} 8 {show(IV[8:] + '1' * 8)} {show(P)} =>", show(ctr(n, chain(n, K, l), N, 8, IV[8:] + "1" * 8, P)))
    T = w * k // 8 if n else 384 if k == 192 else k * rng.randrange(1, 3)
    T = rng.choice([T, next(x for x in range(w, T + 1, w) if x % k == 0)])
    keys, head2 = master(n, K, T, k, l), f"{head} {N} {T}"
    print(f"CTR-Master {head2} {c} {show(IV[c:])} {show(P)} =>", show(ctr(n, keys, N, c, IV[c:] + "0" * c, P)))
    for mode, X in ("CFB", P), ("CBC", P.ljust(ceil(m, w) * w, "0")):
        C = chained(n, keys, N, IV, X, mode)
        print(f"{mode}-encrypt {head2} {show(IV)} {show(X)} => {show(C)}\n{mode}-decrypt {head2} {show(IV)} {show(C)} => {show(X)}")
    if w in (64, 128, 256):
        U = next(x for x in range(w, w * (k + w) + 1, w) if x % (k + w) == 0)
        print(f"OMAC {head} {N} {U} {show(P)} =>", show(omac(n, k, master(n, K, U, k + w, l), N, P)))
    if w in (128, 256):
        c, t = 8 * rng.randrange(w // 32, w // 16 + 1), rng.choice([w, w - 1, rng.randrange(32, w)])
        for name, h, K1, ks in ("ACPKM", f"{head} {N}", K, chain(n, K, l)), ("Master", head2, keys[0], keys):
            C, tag = gcm(n, K1, ks, N, c, t, IV[c:], P, A)
            print(f"GCM-{name}-encrypt {h} {c} {t} {show(IV[c:])} {show(P)} {show(A)} => {show(C + tag)}")
            print(f"GCM-{name}-decrypt {h} {c} {show(IV[c:])} {show(A)} {show(C)} {show(tag)} => {show(P)}")
            print(f"GCM-{name}-decrypt {h} {c} {show(IV[c:])} {show(A + '0')} {show(C)} {show(tag)} => fail 3")

    key, text, nonce, x = rng.randbytes(rng.choice([16, 24, 32])), rng.randbytes(rng.randrange(100)), rng.randbytes(12), lambda s: "x" + s.hex()
    print(f"GCM-ACPKM-encrypt 0 {x(key)} 1024 32 128 {x(nonce)} {x(text)} {x(key)} => {x(AESGCM(key).encrypt(nonce, text, key))}")
    print(f"CTR-ACPKM 0 {x(key)} 1024 32 {x(nonce)} {x(text)} =>",
          x(Cipher(algorithms.AES(key), modes.CTR(nonce + bytes(4))).encryptor().update(text)))
    H = rng.choice([hashes.SHA256, hashes.SHA512])
    key, a, b, i = rng.randbytes(H.digest_size + rng.randrange(40)), rng.randbytes(rng.randrange(9)), rng.randbytes(9), rng.randrange(1, 6)
    print(f"ExtParallelH {H.digest_size} {x(key)} {x(a)} {i} {i} => {x(expand(H, key, a, i * len(key))[-len(key):])}")
    state = key
    for _ in range(i - 1):
        state = expand(H, state, b, len(key))
    print(f"ExtSerialH {H.digest_size} {x(key)} {x(a)} {x(b)} {i} => {x(expand(H, state, a, len(key)))}")
    state, q, i = key[:32], rng.randrange(1, 4), rng.randrange(1, 8)
    for _ in range(ceil(i, q) - 1):
        state = expand(hashes.SHA256, state, b, 32)
    for L, out in (1024 * q, x(AESGCM(expand(hashes.SHA256, state, a, 32)).encrypt(nonce, text, b""))), (1024 * q - 1, "fail 0"):
        print(f"joint 32 {x(key[:32])} 0 {x(key[:32])} 1024 {x(a)} {x(b)} {L} {q} {i} 32 128 {x(nonce)} {x(text)} x => {out}")
