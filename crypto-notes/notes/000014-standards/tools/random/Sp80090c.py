#!/usr/bin/env python3
"""Sp80090c.py SEED COUNT: vectors on random inputs, from a program written from the text. A status other than
SUCCESS is an exception. The DRBG algorithms and conditioning functions are those of convert/."""
import hashlib, os, random, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../convert"))
from Sp80090a import Ctr, Hash, Hmac, x, xor
from Sp80090b import HASHES, vetted
rng = random.Random(int(sys.argv[1]))
b = lambda s: "b" + "".join(str(int(v)) for v in s)
cut = lambda s, n: x(s[:n // 8]) if n % 8 == 0 else "b" + "".join(f"{v:08b}" for v in s)[:n]
near = lambda n: max(n + rng.choice([0, 0, 0, 1, -1]), 0)
up = lambda n, m: -(-n // m)

class Status(Exception): pass

def need(ok):
    if not ok:
        raise Status(-1)

class Sources:
    """Answers are made when they are asked for, with lengths close to the request."""
    def __init__(s, faults, odd=False):
        s.c = rng.randrange(1, 7)
        s.p = rng.randrange(len(HASHES)) if s.c in (1, 4, 5) else rng.choice([128, 192, 256])
        s.key = rng.randbytes({1: 32, 2: s.p // 8, 3: s.p // 8}.get(s.c, 0))
        s.out, s.answers, s.log, s.faults, s.odd = 8 * len(s.f(b"")), [], [], faults, odd
    def f(s, e): return vetted(s.c, s.p, s.key, e)
    def get(s, n, method, target=-1, extra=False):
        s.log += [n, method, target]
        if rng.randrange(s.faults) == 0:
            s.answers.append(e := rng.choice([-1, -2]))
            raise Status(e)
        if extra and s.odd and rng.randrange(4) == 0:  # not whole bytes, which CTR_DRBG's derivation function refuses
            s.answers.append(b(rng.choices([0, 1], k=65)))
            raise Status(-1)
        e = rng.randbytes((16 * up(n, 128) if s.c == 3 and not extra else up(n, 8)) + rng.choice([0, 0, 16]))
        s.answers.append(x(e))
        return e
    def conditioned(s, n, method, target=-1):
        v = up(n, s.out)
        return b"".join(s.f(s.get(up(n, v), method, target)) for _ in range(v))
    def full(s, n, method, target=-1):
        return b"".join(s.f(s.get(s.out + 64, method, target)) for _ in range(up(n, s.out)))[:up(n, 8)]

class Drbg:
    def __init__(s, ample):
        s.kind = rng.randrange(4)
        s.p = rng.choice([1, 2, 3, 4, 8]) if s.kind < 2 else rng.choice([128, 192, 256])
        entry = s.p if s.kind > 1 else 256 if s.p > 1 else None  # Table 3
        highest = 256 if ample else rng.choice([112, 128, 192, 256] + [entry or 192] * 6)
        s.top = highest == entry
        s.m = (Hash, Hmac)[s.kind](HASHES[s.p]) if s.kind < 2 else Ctr(s.p, 128, s.kind == 3)
        s.seedlen, s.states = s.p + 128 if s.kind == 2 else None, [None] * rng.randrange(1 + 2 * ample, 4 + ample)
        s.limits = [highest, 0, s.seedlen or rng.choice([384, 2000, 2000]), 0, 64, rng.choice([64, 256]),
                    rng.choice([900, 320 + 580 * ample]), rng.randrange(1, 4) + 2 * ample]
        s.highest, _, s.most, _, s.pers, s.add, s.bits, s.interval = s.limits
        s.words = [s.kind, s.p, *s.limits, len(s.states)]
    def seed(s, request, n, strength):
        e = request(s.seedlen or n, strength)
        need((s.seedlen or strength) <= 8 * len(e) <= s.most)
        return e
    def find(s, i):
        need(i < len(s.states) and s.states[i])
        return s.states[i]
    def place(s, e, pers, strength):
        need(None in s.states)
        s.states[i := s.states.index(None)] = [s.m.instantiate(e, b"", pers), strength]
        return i
    def instantiate(s, request, want, pers):
        need(max(want, 128) <= s.highest and 8 * len(pers) <= s.pers)
        strength = min(v for v in (128, 192, 256) if v >= want)
        return s.place(s.seed(request, 3 * strength // 2, strength), pers, strength)
    def reseed(s, request, i, a, more=0):
        t = s.find(i)
        need(8 * len(a) <= s.add)
        t[0] = s.m.reseed(t[0], s.seed(request, t[1] + more, t[1]), a)
        return 0
    def generate(s, request, i, n, want, a, more=0):
        t = s.find(i)
        need(n <= s.bits and want <= t[1] and 8 * len(a) <= s.add)
        if t[0][2] > s.interval:
            if not request:
                s.states = [None if j == i or i == 0 else u for j, u in enumerate(s.states)]
                raise Status(-1)
            s.reseed(request, i, a, more)
            a = b""
        out, t[0] = s.m.generate(t[0], up(n, 8), a)
        return out

def session(subs):
    """With subs, the commands go mostly to an RBG1 construction."""
    D, E, access, method, B = Drbg(subs), Drbg(subs), rng.choice([0, 0, 1, 1, 2]), rng.randrange(1, 3), rng.randrange(2)
    physical, ideal = (rng.choices([0, 1], [1, 3], k=2) for _ in "pi")
    S, last, G, line, out = Sources(40, D.kind == 3), set(), None, [], []
    full = lambda m: all(ideal) and (m == 2 or all(physical))
    entropy = lambda n, m: S.get(n, m)[:up(n, 8)] if full(m) else S.full(n, m)
    source = lambda d, m, way=access: lambda n, _: entropy(n, m) if d.seedlen else (S.full, S.get, S.conditioned)[way](n, m)
    own, one, more = source(D, method), source(D, 1), 0 if B else 64
    def given(ok):
        if not ok:
            raise Status("fail")
    def rbg3(want, pers, clear):
        given(D.top)
        need(want <= D.highest)
        i = D.instantiate(one, D.highest, pers)
        if clear:
            last.discard(i)
        return i
    def XOR(i, n, a): return xor(entropy(n, 1), D.generate(one, i, n, D.highest, a))
    def step31(i, a): D.reseed(one, i, S.get(64, 1, extra=True) + a if B and not D.seedlen else a, more)
    def RS(i, n, a):
        given(access < 2)
        last.add(i)
        temp = b""
        while 8 * len(temp) < n:
            step31(i, a)
            temp, a = temp + D.generate(one, i, D.highest, D.highest, a, more), b""
        return temp[:up(n, 8)]
    def direct(i, n, want, a):
        given(access < 2)
        if i in last:
            step31(i, a)
        bits = D.generate(one, i, n, want, a, more)
        last.discard(i)
        return bits
    def above(way, i, a):
        def parent(n, s):
            if way:
                D.reseed(own, i, a)
            return D.generate(own, i, n, s, a)
        if way > 3:
            return source(E, method, access if way == 4 else int(full(method)))
        return parent if way < 2 else lambda n, _: (XOR, RS)[way - 2](i, n, a)
    def rbg1(request, want, pers):
        nonlocal G
        new = Drbg.__new__(Drbg)
        new.__dict__ = {**E.__dict__, "states": [None] * len(E.states)}
        new.instantiate(request, want, pers)
        G = new
        return 0
    def sub(want, pers):
        need(want <= G.find(0)[1] and 8 * len(pers) <= G.pers)
        s = 256 if want > 192 else 128 if want <= 128 else 192
        return G.place(G.seed(lambda n, s: G.generate(None, 0, n, s, b""), 3 * s // 2, s), pers, s)
    for _ in range(30):
        c = rng.choice([1, 4, 6] * (1 if D.states[0] else 20) + [2, 3, 3, 5, 5, 7, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12] +
                       [13, 13, 14, 14] * (3 if G and any(G.states) else bool(G)))
        c = c if not subs else 1 if not D.states[0] else rng.choice([12] + [13, 13, 13, 14] * 9 * bool(G and any(G.states)) + [13, 14] * bool(G))
        d = D if c < 9 else E
        i, j = (rng.choice([0, 0, 0, rng.randrange(len(m.states) + 1)]) for m in (D, E))
        way, n = rng.choice([0, 1, 2, 3 if access < 2 else 2, 4, 5]), rng.choice([0, 8, 13, near(D.highest), near(2 * D.highest), near(d.bits)])
        want = near(rng.choice([0, 112, 112, 128, 128, 192, d.highest, d.highest]))
        want, n = (rng.choice([want, 128, 129, 192, 193, 256, 257]) if c > 12 else 256, 16) if subs else (want, n)
        a, p = (rng.randbytes(rng.choice([0, 0, 1, 8, 8, 9])) for _ in "ap")
        j = rng.randrange(len(E.states)) if c == 13 else j
        args, call = {
            1: ([want, p], lambda: D.instantiate(own, want, p)), 2: ([i, a], lambda: D.reseed(own, i, a)),
            3: ([i, n, want, a], lambda: cut(D.generate(own, i, n, want, a), n)),
            4: ([want - 1, p], lambda: rbg3(want - 1, p, 0)), 5: ([i, n, a], lambda: cut(XOR(i, n, a), n)),
            6: ([want - 1, p], lambda: rbg3(want - 1, p, 1)), 7: ([i, n, a], lambda: cut(RS(i, n, a), n)),
            8: ([i, n, want, a], lambda: cut(direct(i, n, want, a), n)),
            9: ([way, i, a, want, p], lambda: E.instantiate(above(way, i, a), want, p)),
            10: ([way, i, a, j, p], lambda: E.reseed(above(way, i, a), j, p)),
            11: ([way, i, a, j, n, want, p], lambda: cut(E.generate(above(way, i, a), j, n, want, p), n)),
            12: ([way, i, a, want, p], lambda: rbg1(above(way, i, a), want, p)),
            13: ([j, n, want, p], lambda: cut(G.generate(None, j, n, want, p), n)), 14: ([want, p], lambda: sub(want, p))}[c]
        try:
            result = call()
        except Status as e:
            result = e.args[0]
        line, out, S.log = line + [c, *(x(v) if isinstance(v, bytes) else v for v in args)], out + S.log + [result], []
    print("RBG", *D.words, *E.words, S.c, S.p, x(S.key), b(physical), b(ideal), access, method, B, len(S.answers), *S.answers, *line, "=>", *out)

for _ in range(int(sys.argv[2])):
    n, m = rng.randrange(300), rng.randrange(1, 3)
    h = n * (1 - F(1, 2**32)) + rng.choice([0, F(-1, 2**40), F(1, 2**40)])
    print(f"full-entropy {n} {h.numerator} {h.denominator} =>", b([h >= n - F(n, 2**32)]))
    outputs = [(rng.randrange(2), rng.randrange(9), 2, b(rng.choices([0, 1], k=4))) for _ in range(rng.randrange(6))]
    h = sum(F(o[1], 2) for o in outputs if o[0] or m == 2)
    print(f"provided {(n := near(int(h)))} {m}", *sum(outputs, ()), "=>", int(h * 10**9),
          "b" + "".join(o[3][1:] for o in outputs) if h >= n else "fail")
    physical, healthy = (rng.choices([0, 1], k=3) for _ in "ph")
    print(f"continue {m} {b(physical)} {b(healthy)} =>", b([any(v and (u or m == 2) for u, v in zip(physical, healthy))]))
    u, s = rng.randrange(1, 3), rng.choices([0, 1], k=rng.randrange(7))
    lo, hi = near(len(s)), near(len(s))
    print(f"accept {u} {lo} {hi} {b(s)} =>", b(s) if len(s) % u == 0 and lo <= len(s) <= hi else -1)
    p, s, k = rng.randrange(len(HASHES)), rng.randbytes(rng.randrange(40)), rng.choice([128, 192, 256])
    key = rng.randbytes(L := hashlib.new(HASHES[p]).digest_size)
    print(f"HMAC {p} {x(key)} {x(s)} =>", f"{8 * L} {8 * L} {x(vetted(1, p, key, s))}" if L >= 32 else "fail")
    print(f"Block_cipher_df {k} {x(s)} => {k} 128 {x(Ctr(k, 128, True).df(s, 16))}")
    for way in range(3):
        S, target = Sources(9), rng.randrange(-1, 2) if way < 2 else -1
        n = rng.choice([0, 1, near(S.out), near(2 * S.out), rng.randrange(900)])
        try:
            result = cut(S.full(n, m, target), n) if way == 1 else x(S.conditioned(n, m, target)) if n else ("fail", 0, "x")[way]
        except Status as e:
            result = e.args[0]
        print(f"conditioned {S.c} {S.p} {x(S.key)} {way} {n} {m} {target}", *S.answers, "=>", *S.log, result)
    t = bytes(rng.choices(range(2), k=rng.randrange(4)))
    r = rng.choice([None, t, t[1:], t[2:], b"\2" + t[2:], b"\2" + t[1:], b"\2" + t[3:], b"\2" + t, bytes(rng.choices(range(2), k=2))])
    line = [t[i:] for i in range(1, len(t) + 1)]
    uncle = lambda r, t: len(r) == len(t) > 0 and r[1:] == t[1:] and r != t
    print(f"tree {-1 if r is None else x(r)} {x(t)} =>", x(t[1:]) if t else -1, b([r is None or r in line or uncle(r, t[1:])]))
    print(f"siblings {x(r or b'')} {x(t)} =>", b([uncle(r or b"", t)]))
    for subs in False, False, True:
        session(subs)
