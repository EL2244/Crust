#!/usr/bin/env python3
"""Sp800208Second.py SEED COUNT: vectors on random inputs, computed with hashlib by the steps of the text."""
import hashlib, random, sys
from Rfc8391 import Family, address, be, xor

rng = random.Random(int(sys.argv[1]))
x = lambda *s: "x" + b"".join(s).hex()
HASH = [lambda m: hashlib.sha256(m).digest(), lambda m: hashlib.sha256(m).digest()[:24],
        lambda m: hashlib.shake_256(m).digest(32), lambda m: hashlib.shake_256(m).digest(24)]
N, PAD = [32, 24, 32, 24], [32, 4, 32, 4]
many = lambda s: " ".join([str(len(s)), *map(str, s)])

class Functions(Family):
    def __init__(self, f):
        self.w, self.n, self.len1, self.len2, self.len = 16, N[f], 2 * N[f], 3, 2 * N[f] + 3
        self.F, self.H, self.Hmsg, self.PRF, self.keygen = (
            lambda key, m, i=i: HASH[f](be(i, PAD[f]) + key + m) for i in range(5))

class Module:
    """Algorithms 10' and 12'."""
    def __init__(self, f, k, d, L, t, s, prf, seed, root=None):
        self.P, self.k, self.d, self.L, self.t, self.prf, self.seed = Functions(f), k, d, L, t, prf, seed
        self.place, self.idx = address(L, t), t << k
        self.P.key = lambda _, place, i: [self.P.keygen(s, seed + place + be(0, 4) + be(i, 4) + be(j, 4) + bytes(8))
                                          for j in range(self.P.len)]
        self.own = self.P.node(None, seed, self.place, k, 0)
        self.root = root or self.own

    def state(self):
        return f"{self.idx} {x(self.prf)} {x(self.root)} {x(self.seed)}"

    def sign(self, m):
        P, idx = self.P, self.idx
        self.idx += 1
        r = bytes(P.n) if self.L else P.PRF(self.prf, be(idx, 32))
        m = m if self.L else P.Hmsg(r + self.root + be(idx, P.n), m)
        i = idx - (self.t << self.k)
        ots = P.sign(P.key(None, self.place, i), m, self.seed, self.place + be(0, 4) + be(i, 4))
        auth = [P.node(None, self.seed, self.place, j, i >> j ^ 1) for j in range(self.k)]
        return idx, be(idx, -(-self.k * self.d // 8)) + r + b"".join(ots + auth)

def device(f, k, count, top, requests):
    """The key generation of 7.2.2, or the number of the refusal."""
    requests, t, kept = iter(requests), 0, []
    def attempt(t):
        s, prf, skip = next(requests)
        top.idx += skip
        if t >= 1 << k or top.idx >= 1 << k:
            raise IndexError
        bottom = Module(f, k, 2, 0, t, s, prf, top.seed, top.root)
        return bottom, *top.sign(bottom.own)
    for _ in range(count):
        bottom, idx, sig = attempt(t)
        while idx != t:
            t = idx + 1
            bottom, idx, sig = attempt(t)
        kept.append((bottom, sig))
        t += 1
    return kept

def counter(stored, events):
    pending, out = None, []
    for e in events:
        if e == "fail":
            pending = None
        elif isinstance(e, int):
            if e < stored or pending is not None and stored <= pending:
                return "fail"
            pending = e
        elif pending is None or e == "x" and stored <= pending:
            return "fail"
        elif e == "b":
            stored = pending + 1
        else:
            out, pending = out + [pending], None
    return " ".join(map(str, out))

for case in range(int(sys.argv[2])):
    f = case % 4
    H, n, r = HASH[f], N[f], rng.randbytes
    bits = "".join(rng.choice("01") for _ in range(rng.randrange(192, 300)))
    print(f"second.T192 b{bits} => b{bits[:192]}")
    m = r(rng.randrange(200))
    print(f"second.hash {f} {x(m)} => {f} {n} {x(H(m))}")
    t, key = rng.randrange(5), r(n)
    print(f"second.keyed {f} {t} {x(key)} {x(m)} => {x(H(be(t, PAD[f]) + key + m))}")
    b = rng.choice([2, 4, 16])
    chain, digit = [r(n)], rng.randrange(b)
    for _ in range(b - 1):
        chain.append(H(chain[-1]))
    s = rng.randrange(b)
    print(f"second.chain {f} {b} {digit} {x(chain[0])} {x(chain[s])} => {x(chain[-1])} {x(chain[digit])} {int(s == digit)}")
    digest = [rng.randrange(16) for _ in range(rng.randrange(1, 65))]
    c = sum(15 - d for d in digest)
    print(f"second.digits 16 3 {many(digest)} => {c}", *digest, *(int(d, 16) for d in f"{c:03x}"))
    p, v = [r(rng.randrange(30)) for _ in range(3)], r(n)
    print(f"second.prefixed {f} {many([x(a) for a in p])} {x(v)} => {x(H(p[2] + H(p[1] + H(p[0] + v))))}")
    keys, i = [r(9) for _ in range(8)], rng.randrange(8)
    levels, other = [[H(k) for k in keys]], rng.choice([keys[i], r(9)])
    while len(levels[-1]) > 1:
        levels.append([H(a + b) for a, b in zip(levels[-1][::2], levels[-1][1::2])])
    path, v = [levels[j][i >> j ^ 1] for j in range(3)], H(other)
    for j in range(3):
        v = H(path[j] + v) if i >> j & 1 else H(v + path[j])
    print(f"second.merkle {f} 3 {i} {many([x(k) for k in keys])} {x(other)} => {x(levels[3][0])} {x(*path)} {x(v)}")
    P, seed, a, v = Functions(f), r(n), r(24), r(n)
    j = rng.randrange(15)
    print(f"second.masked {f} {x(seed)} {x(a, be(j, 4), be(0, 4))} {x(a, be(j, 4), be(1, 4))} {x(v)} =>",
          x(P.chain(v, j, 1, seed, a)))
    trees = [(rng.randrange(2), 5 + 5 * g + rng.randrange(2), 1 + 4 * g) for g in rng.choices([f, 3 - f], [9, 1], k=3)]
    good = len({t[2] for t in trees}) == 1 and len(set(trees)) == len({t[0] for t in trees})
    print("second.Hss.Approved 3", *(v for t in trees for v in t), "=>", int(good))
    parts = [r(rng.randrange(9)) for _ in range(4)]
    print("second.Hss.device", *map(x, parts), "=>", x(be(2, 4), parts[0]), x(be(1, 4), *parts[1:]))
    d, k = rng.choice([(12, 5), (2, 32), (3, 20), (1, 20)])
    L = rng.randrange(d)
    t, i, j, s = rng.randrange(1 << (d - 1 - L) * k), rng.randrange(1 << k), rng.randrange(P.len), r(n)
    print(f"second.sk 2 {f} {k} {d} 0 {L} {t} {x(s)} {x(seed)} {i} {j} =>",
          x(P.keygen(s, seed + address(L, t, 0, i, j, 0, 0))))
    skip, k = [rng.choice([0, 0, 1, 2]) for _ in range(8)], rng.randrange(1, 4)
    t, kept, j = 0, [], rng.randrange(8)
    for i in range(1 << k):
        kept += [i] * (skip[i] == 0 and t < 1 << k)
        t += skip[i] + 1
    print(f"second.Device.target {many(skip)} {k} {j} => {j + sum(skip[:j])}", *kept)
    events = []
    for q in range(3, 9):
        events += rng.choices([[q, "b", "x"], [q, "b"], [q, "fail"], [q, "x"], [q - 2], ["b"], [q]], [9, 2, 2, 1, 1, 1, 1])[0]
    print(f"second.exports 3 {many(events)} => {counter(3, events)}")
    ots, lms = rng.sample(range(1, 17), rng.randrange(3)), rng.sample(range(5, 25), rng.randrange(4))
    more = rng.sample(range(1, 17), 12)
    print(f"second.supports {many(ots)} {many(lms)} {many(more)} =>",
          int(bool(ots) and {(o - 1) // 4 for o in ots} <= {l // 5 - 1 for l in lms}), int(bool(lms)), int(set(ots) <= set(more)))

for f in range(4):
    n, r = N[f], rng.randbytes
    k, oid = 2, rng.randrange(1 << 32)
    shape, (s, seed, prf) = f"2 {f} {k} 2 {oid}", (r(n) for _ in range(3))
    pk = lambda m: x(be(oid, 4), m.own, m.seed)
    top = Module(f, k, 2, 1, 0, s, prf, seed)
    print(f"second.keyGen {shape} 1 0 {x(bytes(4 + 2 * n))} {x(s)} {x(seed)} {x(prf)} => {top.state()} {pk(top)}")
    for a in (f"fail {x(seed)} {x(prf)}", f"{x(s)} fail {x(prf)}", f"{x(s)} {x(seed)} fail"):
        print(f"second.keyGen {shape} 1 0 {pk(top)} {a} => fail 0")
    print(f"second.sign {shape} {x(r(n + 1))} 1 0 0 {x(s)} {x(prf)} {x(top.root)} {x(seed)} => fail 2")
    print(f"second.sign {shape} {x(r(n))} 1 0 4 {x(s)} {x(prf)} {x(top.root)} {x(seed)} => fail 1")
    requests, count = [(r(n), r(n), rng.choice([0, 0, 1])) for _ in range(4)], rng.randrange(1, 3)
    head = f"second.Device.keyGen {shape} {count} {x(s)} {x(seed)} {x(prf)} 4"
    try:
        kept = device(f, k, count, top, requests)
    except IndexError:
        print(head, *(f"{x(a)} {x(b)} {c}" for a, b, c in requests), "=> fail 1")
        continue
    print(head, *(f"{x(a)} {x(b)} {c}" for a, b, c in requests), "=>", pk(top), *(x(sig) for _, sig in kept),
          *(b.state() for b, _ in kept))
    print(head, f"fail {x(prf)} {requests[0][2]}", *(f"{x(a)} {x(b)} {c}" for a, b, c in requests[1:]), "=> fail 0")
    (bottom, above), m = kept[-1], r(33)
    secret = next(a for a, b, _ in requests if b == bottom.prf)
    bottom.idx += rng.randrange(1 << k)
    head = f"second.Device.sign {shape} {x(m)} {bottom.t} {bottom.idx} {x(secret)} {x(bottom.prf)} {x(bottom.root)} {x(seed)}"
    sig = bottom.sign(m)[1] + above[1 + n:]
    print(head, many([x(sig) for _, sig in kept]), "=>", x(sig))
    print(head, many([x(sig) for _, sig in kept[:-1]]), "=> fail 3")
    print(f"second.XMSSMT.verify {shape} {x(sig)} {x(m)} {pk(top)} => b1")
