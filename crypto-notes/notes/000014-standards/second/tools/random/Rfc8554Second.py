#!/usr/bin/env python3
"""Rfc8554Second.py SEED COUNT: vectors on random inputs from a short implementation over Python's hashlib. The
private-use typecodes from 0xDDDDDDDD stand for trees of heights 0 to 3."""
import functools, hashlib, random, sys

HASH = [lambda m: hashlib.sha256(m).digest(), lambda m: hashlib.sha256(m).digest()[:24],
        lambda m: hashlib.shake_256(m).digest(32), lambda m: hashlib.shake_256(m).digest(24)]
SMALL = 0xDDDDDDDD
be = lambda v, k: v.to_bytes(k, "big")
x = lambda s: "fail" if s is None else "x" + s.hex()

def options(n, w):
    u = -(-8 * n // w)
    v = -(-((2**w - 1) * u).bit_length() // w)
    return u, v, 16 - v * w, u + v

def ots(t):
    H, w = HASH[(t - 1) // 4], 1 << (t - 1) % 4
    n = len(H(b""))
    return H, n, w, *options(n, w)[2:]

def lms(t):
    H, h = (HASH[0], t - SMALL) if t >= SMALL else (HASH[t // 5 - 1], 5 * (t % 5 + 1))
    return H, len(H(b"")), h

def digits(s, w):
    v = int.from_bytes(s, "big")
    return [v >> (8 * len(s) - w * (i + 1)) & 2**w - 1 for i in range(8 * len(s) // w)]

def cksm(t, s):
    _, _, w, ls, _ = ots(t)
    return sum(2**w - 1 - d for d in digits(s, w)) << ls & 0xFFFF

def chains(t, I, q, values, start, stop):
    H, out = ots(t)[0], []
    for i, (v, a, b) in enumerate(zip(values, start, stop)):
        for j in range(a, b):
            v = H(I + be(q, 4) + be(i, 2) + be(j, 1) + v)
        out.append(v)
    return b"".join(out)

def ots_k(t, I, q, xs):
    H, _, w, _, p = ots(t)
    return H(I + be(q, 4) + b"\x80\x80" + chains(t, I, q, xs, [0] * p, [2**w - 1] * p))

def ots_sign(t, I, q, xs, msg, C):
    H, _, w, _, p = ots(t)
    Q = H(I + be(q, 4) + b"\x81\x81" + C + msg)
    return be(t, 4) + C + chains(t, I, q, xs, [0] * p, digits(Q + be(cksm(t, Q), 2), w))

def leaf(o, I, seed, q):
    H, *_, p = ots(o)
    return [H(I + be(q, 4) + be(i, 2) + b"\xff" + seed) for i in range(p)]

@functools.lru_cache
def tree(t, o, I, seed):
    H, _, h = lms(t)
    T = {r: H(I + be(r, 4) + b"\x82\x82" + ots_k(o, I, r - 2**h, leaf(o, I, seed, r - 2**h))) for r in range(2**h, 2 << h)}
    for r in range(2**h - 1, 0, -1):
        T[r] = H(I + be(r, 4) + b"\x83\x83" + T[2 * r] + T[2 * r + 1])
    return T

def lms_public(t, o, I, seed):
    return be(t, 4) + be(o, 4) + I + tree(t, o, I, seed)[1]

def lms_sign(t, o, I, seed, q, msg, C):
    h, T = lms(t)[2], tree(t, o, I, seed)
    path = b"".join(T[(2**h + q >> i) ^ 1] for i in range(h))
    return be(q, 4) + ots_sign(o, I, q, leaf(o, I, seed, q), msg, C) + be(t, 4) + path

def spoil(rng, s):
    """One bit changed, a byte dropped or a byte added."""
    k = rng.randrange(len(s))
    return rng.choice([s[:k] + bytes([s[k] ^ 1 << rng.randrange(8)]) + s[k + 1:], s[:-1], s + b"\0", s[:k]])

def verdicts(rng, op, pub, msg, sig):
    print(f"second.{op} {x(pub)} {x(msg)} {x(sig)} => 1")
    print(f"second.{op} {x(spoil(rng, pub))} {x(msg)} {x(sig)} => 0")
    print(f"second.{op} {x(pub)} {x(msg + b'0')} {x(sig)} => 0")
    print(f"second.{op} {x(pub)} {x(msg)} {x(spoil(rng, sig))} => 0")

def session(rng, types, steps):
    """Signs with fresh draws each time, some of which fail. Gives the line and the last signature."""
    L, run, out = len(types), [], []
    def draw(fail):
        keys = [(rng.randbytes(16), rng.randbytes(lms(t)[1])) for t, _ in types]
        keys = [rng.choice([(None, S), (I, None)]) if rng.random() < fail else (I, S) for I, S in keys]
        Cs = [None if rng.random() < fail else rng.randbytes(ots(o)[1]) for _, o in types]
        run.extend(f"1 {d} {x(I)} {x(S)} 2 {d} {x(C)}" for d, ((I, S), C) in enumerate(zip(keys, Cs)))
        return keys, Cs
    def renew(d, state, new, Cs):
        keys, q, sigs = map(list, state)
        for i in range(d, L):
            if None in new[i] or i and Cs[i - 1] is None:
                return None
            keys[i], q[i] = new[i], 0
            if i:
                sigs[i - 1] = lms_sign(*types[i - 1], *keys[i - 1], q[i - 1], lms_public(*types[i], *keys[i]), Cs[i - 1])
                q[i - 1] += 1
        return keys, q, sigs
    if L > 1 and renew(0, [[None] * L] * 3, *draw(0.3)) is None:
        run.append("3"); out.append("fail")
    state = renew(0, [[None] * L] * 3, *draw(0))
    pub, last = be(L, 4) + lms_public(*types[0], *state[0][0]), None
    run.append("3"); out.append(x(pub))
    spent = lambda q, i: q[i] == 2 ** lms(types[i][0])[2]
    for _ in range(steps):
        new, Cs = draw(0.1)
        msg = rng.randbytes(rng.randrange(9))
        run.append(f"4 {x(msg)}")
        d = min(d for d in range(L + 1) if all(spent(state[1], i) for i in range(d, L)))
        after = renew(d, state, new, Cs) if d else None
        if after is None or Cs[-1] is None:
            out.append("fail")
            continue
        keys, q, sigs = state = after
        sig = be(L - 1, 4) + b"".join(sigs[i] + lms_public(*types[i + 1], *keys[i + 1]) for i in range(L - 1))
        sig += lms_sign(*types[-1], *keys[-1], q[-1], msg, Cs[-1])
        q[-1] += 1
        last = pub, msg, sig
        out.append(x(HASH[0](sig)))
        if all(spent(q, i) for i in range(L)):
            out.append("-1")
            break
        out.extend(map(str, q))
    print("second.HSS.session", L, *(f"{t} {o}" for t, o in types), *run, "=>", *out)
    return last

def main(ots_types, lms_types, verify):
    rng = random.Random(int(sys.argv[1]))
    for count in range(int(sys.argv[2])):
        s, w = rng.randbytes(rng.randrange(1, 9)), rng.choice([1, 2, 4, 8])
        i, j = rng.randrange(8 * len(s) // w + 1), rng.randrange(len(s) + 1)
        print(f"second.coef {x(s)} {i} {w} =>", (digits(s, w) + ["fail"])[i])
        print(f"second.bytes {x(s)} {j // 2} {j} =>", x(s[j // 2:j + 1] if j < len(s) else None))
        n = rng.randrange(1, 65)
        print(f"second.B {n} {w} =>", *options(n, w))
        cheap = [o for o in ots_types if ots(o)[2] <= 2]
        tall = count % 10 == 0
        o, t = rng.choice(cheap if tall else ots_types), rng.choice(lms_types if tall else range(SMALL, SMALL + 4))
        t = SMALL + t % 2 if ots(o)[2] == 8 else t
        (H, n, w, ls, p), m = ots(o), lms(t)[1]
        I, q, msg, C, seed = rng.randbytes(16), rng.randrange(2**32), rng.randbytes(rng.randrange(99)), rng.randbytes(n), rng.randbytes(m)
        s = rng.choice([rng.randbytes(n), bytes(n), b"\xff" * n])
        print(f"second.Cksm {o} {x(s)} => {cksm(o, s)}")
        xs = [rng.randbytes(n) for _ in range(p)]
        head, sig = be(o, 4) + I + be(q, 4), ots_sign(o, I, q, xs, msg, C)
        print(f"second.LMOTS.keys {o} {x(I)} {q} {x(b''.join(xs))} => {x(head + b''.join(xs))} {x(head + ots_k(o, I, q, xs))}")
        print(f"second.LMOTS.sign {o} {x(I)} {q} {x(b''.join(xs))} {x(msg)} {x(C)} => {x(sig)}")
        verdicts(rng, "LMOTS.verify", head + ots_k(o, I, q, xs), msg, sig)
        q, pub = rng.randrange(2 ** lms(t)[2]), lms_public(t, o, I, seed)
        sig = lms_sign(t, o, I, seed, q, msg, C)
        print(f"second.LMS.publicKey {t} {o} {x(I)} {x(seed)} => {x(pub)} {x(pub[24:])} 0")
        print(f"second.LMS.sign {t} {o} {x(I)} {x(seed)} {q} {x(msg)} {x(C)} => {x(sig)} {q + 1}")
        print(f"second.LMS.sign {t} {o} {x(I)} {x(seed)} {2 ** lms(t)[2]} {x(msg)} {x(C)} => fail")
        print(f"second.lms_signature {x(sig + msg)} => {x(sig)} {x(msg)}")
        print(f"second.lms_public_key {x(pub + msg)} => {x(pub)} {x(msg)}")
        verdicts(rng, "LMS.verify", pub, msg, sig)
        L = rng.choice([1, 2, 3, rng.randrange(1, 9)])
        last = session(rng, [(SMALL + rng.randrange(3 if L < 4 else 2), rng.choice(cheap)) for _ in range(L)], 9)
        if last:
            verdicts(rng, "HSS.verify", *last)
        if verify and t < SMALL:
            verdicts(rng, "verify", be(1, 4) + pub, msg, be(0, 4) + sig)

if __name__ == "__main__":
    main(range(1, 5), [5], False)
