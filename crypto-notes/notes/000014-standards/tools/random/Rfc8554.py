#!/usr/bin/env python3
"""Rfc8554.py SEED COUNT: vectors on random inputs from Python's integers and hashlib."""
import hashlib, random, sys

def vectors(rng, count, hashes):
    """hashes lists the first LMS and LM-OTS typecodes of each hash function, with the function."""
    x = lambda b: "x" + b.hex()
    for _ in range(count):
        for n, name in (1, "u8str"), (2, "u16str"), (4, "u32str"):
            v = rng.choice([rng.randrange(256 ** n), 256 ** n - 1, 256 ** n])
            yield f"{name} {v} => {x(v.to_bytes(n)) if v < 256 ** n else 'fail'}"
        S = rng.randbytes(4)
        yield f"strTou32 {x(S)} => {int.from_bytes(S)}"
        S = rng.randbytes(rng.randrange(1, 9))
        i, j = rng.randrange(len(S) + 1), rng.randrange(len(S) + 1)
        yield f"byte {x(S)} {i} => {x(S[i:i + 1]) if i < len(S) else 'fail'}"
        s = max(0, j + 1 - i + rng.choice([0, 0, 1, -1]))
        yield f"bytes {x(S)} {i} {j} {s} => {x(S[i:j + 1]) if j < len(S) and s == j + 1 - i else 'fail'}"
        bits = "".join(f"{b:08b}" for b in S)
        for w in range(10):
            for i in rng.randrange(len(bits) // max(w, 1) + 1), len(bits) // max(w, 1):
                digit = bits[w * i:w * i + w]
                yield f"coef {x(S)} {i} {w} => {int(digit, 2) if w in (1, 2, 4, 8) and digit else 'fail'}"
        for lms, ots, H in hashes:
            M, n = rng.randbytes(rng.randrange(200)), len(H(b""))
            a, b = rng.randrange(5), rng.randrange(4)
            yield f"LMS.H {lms + a} {x(M)} => {x(H(M))}"
            yield f"LMOTS.H {ots + b} {x(M)} => {x(H(M))}"
            h = 5 * a + 5
            SEED, I, q, i = rng.randbytes(n), rng.randbytes(16), rng.randrange(2 ** h), rng.randrange(n + 2)
            yield f"LMS.x {lms + a} {ots + b} {x(SEED)} {x(I)} {q} {i} => {x(H(I + q.to_bytes(4) + i.to_bytes(2) + bytes([255]) + SEED))}"
            i = rng.randrange(h)
            yield f"LMS.sibling {lms + a} {q} {i} => {int(f'1{q:0{h}b}'[:h - i] + '10'[q >> i & 1], 2)}"
            levels = [rng.randrange(3) for _ in range(rng.randrange(1, 9))]
            q = [rng.choice([0, 32, 2 ** (5 * a + 5) - 1] + 4 * [2 ** (5 * a + 5)]) for a in levels]
            d = max([i + 1 for i, a in enumerate(levels) if q[i] < 2 ** (5 * a + 5)], default="fail")
            yield f"HSS.sign.while {len(q)} {' '.join(f'{lms + a} {k}' for a, k in zip(levels, q))} => {d}"
    for lms, ots, H in hashes:
        n, I = len(H(b"")), rng.randbytes(16)
        xs, q = rng.randbytes((n + 2) * n), rng.randrange(2 ** 32)
        for k in -1, 0, n + 1:
            key = x((ots + 3).to_bytes(4) + I + q.to_bytes(4) + xs) if k < 0 else "fail"
            yield f"LMOTS.generatePrivateKey {ots + 3} {x(I)} {q} {x(xs)} {k} => {key}"
        yield f"LMOTS.sign {ots + 3} {x(I)} {q} {x(xs)} x fail => fail"
        leaves = [rng.randbytes(n) for _ in range(32)]
        level = [H(I + (32 + i).to_bytes(4) + b"\x82\x82" + K) for i, K in enumerate(leaves)]
        while (k := len(level) // 2) > 0:
            level = [H(I + (k + i).to_bytes(4) + b"\x83\x83" + level[2 * i] + level[2 * i + 1]) for i in range(k)]
        yield f"LMS.root {lms} {ots} {x(I)} {x(b''.join(leaves))} => {x(level[0])} {x(level[0])}"

if __name__ == "__main__":
    print(*vectors(random.Random(int(sys.argv[1])), int(sys.argv[2]), [(5, 1, lambda M: hashlib.sha256(M).digest())]), sep="\n")
