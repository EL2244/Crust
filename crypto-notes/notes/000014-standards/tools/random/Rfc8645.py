#!/usr/bin/env python3
"""Rfc8645.py SEED COUNT: vectors on random inputs. With AES, each section is processed by the base mode of
pycryptodome, and HKDF comes from the package cryptography. For other sizes, the modes are written out here
on integers, over the simple permutation of the runner."""
import random, sys
from Crypto.Cipher import AES
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.kdf.hkdf import HKDFExpand
rng = random.Random(int(sys.argv[1]))  # the Mersenne Twister
x = lambda s: "x" + s.hex()
b = lambda v, n: "b" + (format(v, f"0{n}b") if n else "")
ceil = lambda p, q: -(-p // q)
xor = lambda p, q: bytes(u ^ v for u, v in zip(p, q))
expand = lambda K, label, L, H=hashes.SHA256: HKDFExpand(H(), L, label).derive(K)

def aes():
    ecb = lambda K, X: AES.new(K, AES.MODE_ECB).encrypt(X)
    acpkm = lambda K: ecb(K, bytes(range(128, 160)))[:len(K)]
    def ctr(keys, N, ICN, start, P):
        return b"".join(AES.new(next(keys), AES.MODE_CTR, nonce=ICN, initial_value=start + i // 16).encrypt(P[i:i + N])
                        for i in range(0, len(P), N))
    def chain(K):
        while True:
            yield K
            K = acpkm(K)
    def master(K, T, d):
        S = ctr(chain(K), T, b"\xff" * 8, 0, bytes(12 * d))
        return (S[i:i + d] for i in range(0, len(S), d))
    def gcm(keys, K1, N, ICN, P, A):
        # The tag depends on C, so it is the tag under K1 of the plaintext that GCM encrypts to C.
        C = ctr(keys, N, ICN, 2, P)
        g = AES.new(K1, AES.MODE_GCM, nonce=ICN)
        g.update(A)
        assert g.encrypt(AES.new(K1, AES.MODE_CTR, nonce=ICN, initial_value=2).decrypt(C)) == C
        return C, g.digest()
    k = rng.choice([16, 24, 32])
    K, N, T = rng.randbytes(k), 16 * rng.randint(1, 3), 2 * k * rng.randint(1, 2)
    P, A, IV = rng.randbytes(rng.choice([0, 1, N, N + 1, rng.randrange(150)])), rng.randbytes(rng.randrange(40)), rng.randbytes(16)
    head, c, t = f"1 128 {x(K)} {8 * N} {8 * T}", rng.randint(4, 12), rng.randint(0, 16)
    for name, keys in ("CTR-ACPKM", chain(K)), ("CTR-ACPKM-Master", master(K, T, k)):
        print(f"{name}-Encrypt {head} {8 * c} {x(IV[c:])} {x(P)} => {x(ctr(keys, N, IV[c:], 0, P))}")
    for name, keys, K1 in ("GCM-ACPKM", chain(K), K), ("GCM-ACPKM-Master", master(K, T, k), next(master(K, T, k))):
        C, tag = gcm(keys, K1, N, IV[4:], P, A)
        print(f"{name}-Encrypt {head} 32 {8 * t} {x(IV[4:])} {x(P)} {x(A)} => {x(C + tag[:t])}")
        print(f"{name}-Decrypt {head} 32 {8 * t} {x(IV[4:])} {x(A)} {x(C)} {x(tag[:t])} => {x(P)}")
        print(f"{name}-Decrypt {head} 32 128 {x(IV[4:])} {x(A + b'0')} {x(C)} {x(tag)} => fail")
        print(f"{name}-Decrypt {head} 32 128 {x(IV[4:])} {x(A)} {x(C)} {x(tag[:15])} => fail")
    for name, M, mode in ("CBC", (P + IV)[:16 * (len(P) // 16 + 1)], {"mode": AES.MODE_CBC}), \
                         ("CFB", P + b"0", {"mode": AES.MODE_CFB, "segment_size": 128}):
        keys, C = master(K, T, k), IV
        for i in range(0, len(M), N):
            C += AES.new(next(keys), iv=C[-16:], **mode).encrypt(M[i:i + N])
        print(f"{name}-ACPKM-Master-Encrypt {head} {x(IV)} {x(M)} => {x(C[16:])}")
        print(f"{name}-ACPKM-Master-Decrypt {head} {x(IV)} {x(C[16:])} => {x(M)}")
    t, i = rng.randint(1, 9), rng.randint(1, 5)
    S = AES.new(K, AES.MODE_CTR, nonce=b"", initial_value=0).encrypt(bytes(t * k))
    print(f"ExtParallelC 1 128 {x(K)} {t} {8 * k * (t - 1)} => {x(S[-k:])}")
    for _ in range(i):
        J, state = ceil(k, 16), K
        S = AES.new(K, AES.MODE_CTR, nonce=b"", initial_value=0).encrypt(bytes(32 * J))
        first, K = (first if _ else K), S[16 * J:][:k]
    print(f"ExtSerialC 1 128 {x(first)} {i} => {x(state + S[:k])}")
    K, q, i, l1, l2 = rng.randbytes(32), rng.randint(1, 3), rng.randint(1, 9), rng.randbytes(3), rng.randbytes(rng.randrange(3))
    state = K
    for _ in range(ceil(i, q) - 1):
        state = expand(state, l2, 32)
    Kj = expand(state, l1, 32)
    print(f"ExtSerialH-SHA-256 {x(K)} {x(l1)} {x(l2)} {ceil(i, q)} => {x(Kj)}")
    L = q * 8 * N + rng.randrange(2)
    print(f"rekey-joint 1 128 {x(K)} {8 * N} {q} 32 128 {x(l1)} {x(l2)} {b(L, 12)} {b(i, 8)} {x(IV[4:])} {x(P)} {x(A)} =>",
          x(b"".join(gcm(chain(Kj), Kj, N, IV[4:], P, A))))
    K, t = rng.randbytes(rng.randint(48, 64)), rng.randint(1, 9)
    print(f"ExtParallelH-SHA-384 {x(K)} {x(l2)} {t} {8 * len(K) * (t - 1)} =>",
          x(expand(K, l2, t * len(K), hashes.SHA384)[-len(K):]))
    print(f"rekey-expand-SHA-384 {x(K)} {x(l1)} => {x(expand(K, l1, len(K), hashes.SHA384))}")

def other():
    """A string is a pair of its value and its length."""
    n, k = rng.choice([64, 128, 256, 256, 80, 512, 16 * rng.randint(4, 32)]), 8 * rng.randint(16, 64)
    def E(K, X, n=n):
        h, r = K * K % (2**n - 1), (n // 2 + 1) % n
        y = (X ^ h) * 3 % 2**n
        return (((y << r | y >> n - r) % 2**n) * 3 + h) % 2**n
    join = lambda blocks, n=n: sum(v << n * i for i, v in enumerate(reversed(blocks)))
    top = lambda blocks, m, n=n: join(blocks, n) >> n * len(blocks) - m
    cut = lambda v, m, d: [v >> m - d * (i + 1) & 2**d - 1 for i in range(m // d)]
    acpkm = lambda K: top([E(K, D) for D in cut(int.from_bytes(bytes(range(128, 256))), 1024, n)[:ceil(k, n)]], k)
    def chain(K, l):
        return [K] + chain(acpkm(K), l - 1) if l else []
    inc = lambda X, c, j: X >> c << c | (X + j) % 2**c
    ctr = lambda keys, N, c, X, P, m: P ^ top([E(keys[j * n // N], inc(X, c, j)) for j in range(ceil(m, n))], m)
    master = lambda K, T, d, l: cut(ctr(chain(K, ceil(d * l, T)), T, n // 2, 2**n - 2**(n // 2), 0, d * l), d * l, d)
    K, N, m = rng.getrandbits(k), n * rng.randint(1, 3), rng.choice([0, 1, n, n + 1, 3 * n, rng.randrange(5 * n)])
    P, IV, l = rng.getrandbits(m), rng.getrandbits(n), ceil(m, N)
    lcm = lambda p, q: next(p * i for i in range(1, q + 1) if p * i % q == 0)
    T, c = lcm(n, k), 8 * rng.randint(4, 3 * n // 32)
    head = f"0 {n} {b(K, k)} {N} {T}"
    print(f"ACPKM {head} => {b(acpkm(K), k)}")
    print(f"ACPKM-Master {head} {T} 2 => {b(join(master(K, T, T, 2), T), 2 * T)}")
    for name, keys in ("CTR-ACPKM", chain(K, l)), ("CTR-ACPKM-Master", master(K, T, k, l)):
        C = ctr(keys, N, c, IV >> c << c, P, m)
        print(f"{name}-Encrypt {head} {c} {b(IV >> c, n - c)} {b(P, m)} => {b(C, m)}")
        print(f"{name}-Decrypt {head} {c} {b(IV >> c, n - c)} {b(C, m)} => {b(P, m)}")
    # A message of j complete blocks and r further bits.
    j, r = m // n, rng.choice([1, n - 1, n, rng.randint(1, n)])
    blocks, last, keys = cut(P, j * n, n), rng.getrandbits(r), master(K, T, k, j * n // N + 1)
    cbc, cfb = [IV], [IV]
    for i, X in enumerate(blocks + [IV]):
        cbc.append(E(keys[i * n // N], X ^ cbc[-1]))
        cfb.append(E(keys[i * n // N], cfb[-1]) ^ X if i < j else E(keys[-1], cfb[-1]) >> n - r ^ last)
    for name, p, c, m1 in ("CBC", join(blocks + [IV]), join(cbc[1:]), j * n + n), \
                          ("CFB", join(blocks) << r | last, join(cfb[1:-1]) << r | cfb[-1], j * n + r):
        print(f"{name}-ACPKM-Master-Encrypt {head} {b(IV, n)} {b(p, m1)} => {b(c, m1)}")
        print(f"{name}-ACPKM-Master-Decrypt {head} {b(IV, n)} {b(c, m1)} => {b(p, m1)}")
    if n in (64, 128, 256):
        T1 = lcm(n, k + n)
        keys, C = master(K, T1, k + n, j * n // N + 1), 0
        for i, X in enumerate(blocks):
            C = E(keys[i * n // N] >> n, X ^ C)
        K1 = keys[-1] % 2**n
        SK = K1 if r == n else (2 * K1 % 2**n) ^ (K1 >> n - 1) * {64: 0x1b, 128: 0x87, 256: 0x425}[n]
        tag = E(keys[-1] >> n, ((2 * last + 1) << n >> r + 1) ^ C ^ SK)
        print(f"OMAC-ACPKM-Master 0 {n} {b(K, k)} {N} {T1} {b(join(blocks) << r | last, j * n + r)} => {b(tag, n)}")
    if n in (128, 256):
        reverse = lambda v: int(format(v, f"0{n}b")[::-1], 2)
        def mul(X, Y):
            X, Y, Z, f = reverse(X), reverse(Y), 0, 2**n | {128: 0x87, 256: 0x425}[n]
            for i in range(n):
                Z ^= (X >> i & 1) * Y << i
            for i in reversed(range(n)):
                Z ^= (Z >> n + i & 1) * f << i
            return reverse(Z)
        c, t, a = 8 * rng.randint(n // 32, n // 16), rng.randint(0, n), rng.choice([0, n, rng.randrange(3 * n)])
        A, ICB = rng.getrandbits(a), IV >> c << c | 1
        print(f"ACPKM-mul {b(IV, n)} {b(K % 2**n, n)} => {b(mul(IV, K % 2**n), n)}")
        for name, keys in ("ACPKM", chain(K, l + 1)), ("ACPKM-Master", master(K, T, k, l + 1)):
            # The counter wraps round.
            print(f"{name}-GCTR {head} {c} 0 {b(IV | 2**c - 2, n)} {b(P, m)} => {b(ctr(keys, N, c, IV | 2**c - 2, P, m), m)}")
            C, S = ctr(keys, N, c, ICB + 1, P, m), 0
            for X in cut(A << -a % n, a + -a % n, n) + cut(C << -m % n, m + -m % n, n) + [a << n // 2 | m]:
                S = mul(S ^ X, E(keys[0], 0))
            tag = (E(keys[0], ICB) ^ S) >> n - t
            print(f"GCM-{name}-Encrypt {head} {c} {t} {b(IV >> c, n - c)} {b(P, m)} {b(A, a)} => {b(C << t | tag, m + t)}")
            print(f"GCM-{name}-Decrypt {head} {c} {t} {b(IV >> c, n - c)} {b(A, a)} {b(C, m)} {b(tag, t)} => {b(P, m)}")
    n, t, i = 8 * rng.randint(1, 9), rng.randint(1, 3), rng.randint(1, 4)
    print(f"ExtParallelC 0 {n} {b(K, k)} {t} {k * (t - 1)} =>",
          b(top([E(K, j, n) for j in range(ceil(t * k, n))], t * k, n) % 2**k, k))
    state, J = K, ceil(k, n)
    for _ in range(i - 1):
        state = top([E(state, J + j, n) for j in range(J)], k, n)
    print(f"ExtSerialC 0 {n} {b(K, k)} {i} => {b(state << k | top([E(state, j, n) for j in range(J)], k, n), 2 * k)}")

def counting():
    W = [rng.randint(1, 4) for _ in range(rng.randrange(5))]
    leaves = [[]]
    for j, w in enumerate(W):
        leaves = [parent + [j + 1, i * w + v + 1] for i, parent in enumerate(leaves) for v in range(w)]
    i = rng.randrange(len(leaves))
    print("ExtKeyTree", i + 1, *W, "=>", *leaves[i], *leaves[i])
    print("ExtKeyTree", rng.choice([0, len(leaves) + 1]), *W, "=> fail")
    N, q, lengths = rng.randint(1, 9), rng.randrange(5), [rng.randrange(12) for _ in range(6)]
    before, after = (sum(min(N, v) for v in lengths[:i]) for i in (q, q + 1))
    for L in before - 1, before, after - 1, after:
        print("rekey-explicit", max(L, 0), N, q, *lengths, "=>", before, b(before <= max(L, 0) < after, 1))
    m, s = rng.randint(1, 99), rng.randrange(12)
    print(f"rekey-implicit {L} {m} => {L // m}")
    a, c = rng.choice([rng.getrandbits(s), 2**s - 1]), rng.randint(0, s)
    print(f"rekey-notation {c} {b(a, s)} => {b(a >> c << c | (a + 1) % 2**c, s)} {b(2**c - 1, c)}")
    print(f"rekey-first {N} {b(a, s)} => {b(a >> max(s - N, 0), min(s, N))}")
    print(f"rekey-chain {a} {q} =>", *((a + 1 << i) - 1 for i in range(q)))

for _ in range(int(sys.argv[2])):
    aes(), other(), counting()
