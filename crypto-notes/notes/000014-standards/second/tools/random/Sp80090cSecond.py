#!/usr/bin/env python3
"""Sp80090cSecond.py SEED COUNT: random calls on random constructions, computed step by step as in the text, with
hashlib, hmac, the package cryptography and the algorithms of convert/Sp80090a.py."""
import hashlib, hmac, os, random, sys
from fractions import Fraction
from cryptography.hazmat.primitives import cmac
from cryptography.hazmat.primitives.ciphers import algorithms
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../convert"))
from Sp80090a import Ctr, Hash, Hmac, x, xor
rng = random.Random(int(sys.argv[1]))
HASHES = ["sha256", "sha512_256", "sha3_256", "sha384", "sha3_384", "sha512", "sha3_512"]
up = lambda a, b: -(-a // b)
cut = lambda s, n: x(s[:n // 8]) if n % 8 == 0 else "b" + "".join(f"{c:08b}" for c in s)[:n]
text = lambda most=12: rng.choice([b"", rng.randbytes(rng.randrange(most + 1))])
many = lambda words: f"{len(words)} " + " ".join(map(str, words))

class Status(Exception): pass
def check(ok):
    if not ok:
        raise Status(-1)

class Cond:
    def __init__(s, kind, i):
        s.kind, s.name, s.E = kind, HASHES[i], Ctr(128 + 64 * (i % 3), 128, True)
        s.len = 16 if kind > 3 else hashlib.new(s.name).digest_size
        s.key = rng.randbytes({2: s.len, 4: s.E.k, 5: s.E.k}.get(kind, 0))
        s.spec = f"{kind} {i} {x(s.key)}"
    def __call__(s, m):
        if s.kind == 4:
            c = cmac.CMAC(algorithms.AES(s.key)); c.update(m); return c.finalize()
        check(s.kind != 5 or len(m) % 16 == 0)
        return [lambda: hashlib.new(s.name, m).digest(), lambda: hmac.digest(s.key, m, s.name),
                lambda: Hash(s.name).df(m, s.len), 0, lambda: s.E.bcc(s.key, m), lambda: s.E.df(m, 16)][s.kind - 1]()
def cond():
    kind = rng.randrange(1, 7)
    return Cond(kind, rng.randrange(3 if kind > 3 else 7))

class Sources:
    """Draws an answer when it is asked, mostly of a usable length."""
    def __init__(s, faults=0.04): s.answers, s.log, s.faults = [], [], faults
    def entropy(s, n, method, target=-1):
        s.log += [n, method, target]
        r = rng.random()
        if r < s.faults:
            s.answers.append(1 + (r < s.faults / 2))
            raise Status(-s.answers[-1])
        m = rng.randbytes(max(0, 16 * up(n, 128) + (16 * rng.randrange(3) if r < .9 else rng.randrange(-9, 9))))
        s.answers.append(x(m))
        return m
    def call(s, code, a, b, c, X):
        check(code == 4)
        return x(s.entropy(a, b, c))

def conditioned_input(R, C, n, method, target=-1):
    v, out = up(n, 8 * C.len), b""
    for i in range(v):
        out += C(R.entropy(up(n, v), method, target))
    return out
def full_entropy_input(R, C, n, method, target=-1):
    temp, ctr = b"", 0
    while ctr < n:
        temp += C(R.entropy(8 * C.len + 64, method, target))
        ctr += 8 * C.len
    return temp[:up(n, 8)]
def full(R, C, n, method):
    if C:
        return full_entropy_input(R, C, n, method)
    m = R.entropy(n, method)
    check(8 * len(m) >= n)
    return m[:up(n, 8)]

class Source:
    def __init__(s, kind, devices, device=0, C=None, method=1, handle=0, a=b"", b=b""):
        s.__dict__.update(locals())
        s.R = devices[device]
        s.spec = f"{kind} {device} " + ["", f"{method}", f"{C and C.spec} {method}", f"{C.spec if C else '0 0 x'} {method}",
                                        f"{handle} {x(a)} {x(b)}", f"{handle} {x(a)}", f"{handle} {x(a)}"][kind]
    def __call__(s, n, strength):
        check(s.kind)
        if s.kind < 4:
            return [s.R.entropy, lambda *a: conditioned_input(s.R, s.C, *a), lambda *a: full(s.R, s.C, *a)][s.kind - 1](n, s.method)
        if s.kind == 6:
            return s.R.rbg3(s.handle, n, s.a)
        if s.kind == 4:
            s.R.reseed(s.handle, s.a)
        return s.R.generate(s.handle, n, strength, s.b if s.kind == 4 else s.a)

class Design:
    def __init__(s, kind=None, i=None, top=None, interval=None, most=None):
        s.kind = kind or rng.randrange(1, 5)
        s.i = rng.randrange(3 if s.kind > 2 else 7) if i is None else i
        s.m = Ctr(128 + 64 * s.i, 128, s.kind == 4) if s.kind > 2 else [Hash, Hmac][s.kind - 1](HASHES[s.i])
        s.top = top or rng.choice([256, 256, 192, 128, 112] if s.kind < 3 else [128 + 64 * s.i])
        s.seedlen = 8 * s.m.seedlen if s.kind == 3 else None
        s.length, s.p, s.a = s.seedlen or rng.choice([4096, 4096, 512]), 160, s.seedlen or 400
        s.most, s.interval = most or 1024, interval or rng.choice([2, 5, 100])
        s.spec = many([s.kind, s.i, s.top, s.length, s.p, s.a, s.most, s.interval])
    def amount(s, purpose, strength): return s.seedlen or [3 * strength // 2, strength, strength + 64][purpose]
    def fits(s, m, strength):
        check((s.seedlen or strength) <= 8 * len(m) <= s.length)
        return m

class Drbg:
    """Section 9 of SP 800-90A. A state is [working state, strength, bits since seeding]."""
    limit, purpose = None, 1
    def __init__(s, d, k, seed, again): s.d, s.states, s.seed, s.again = d, [None] * k, seed, again
    def state(s, h):
        check(h < len(s.states) and s.states[h])
        return s.states[h]
    def store(s, W, strength):
        check(None in s.states)
        h = s.states.index(None)
        s.states[h] = [W, strength, 0]
        return h
    def instantiate(s, strength, p):
        check(max(strength, 128) <= s.d.top and 8 * len(p) <= s.d.p)
        strength = min(t for t in (128, 192, 256) if t >= strength)
        return s.store(s.d.m.instantiate(s.d.fits(s.seed(s.d.amount(0, strength), strength), strength), b"", p), strength)
    def reseed(s, h, a):
        S = s.state(h)
        check(8 * len(a) <= s.d.a)
        S[0], S[2] = s.d.m.reseed(S[0], s.d.fits(s.again(s.d.amount(s.purpose, S[1]), S[1]), S[1]), a), 0
    def exhausted(s, h, a): s.reseed(h, a)
    def generate(s, h, n, strength, a, force=False):
        S = s.state(h)
        check(n <= s.d.most and strength <= S[1] and 8 * len(a) <= s.d.a)
        if force or S[0][2] > s.d.interval or s.limit and S[2] >= s.limit:
            s.exhausted(h, a)
            a = b""
        out, S[0] = s.d.m.generate(S[0], up(n, 8), a)
        S[2] += n
        return out
    def refuse(s, *_): check(False)
    entropy = rbg3 = rbg3_instantiate = sub = refuse
    def call(s, code, a, b, c, X):
        return [lambda: s.instantiate(a, X), lambda: cut(s.generate(a, b, c, X), b), lambda: s.reseed(a, X) or 0, s.refuse,
                lambda: s.rbg3_instantiate(a, X), lambda: cut(s.rbg3(a, b, X), b), lambda: s.sub(a, X),
                0, lambda: s.generate(a, b, c, X) and 0][code - 1]()

class Rbg1(Drbg):
    own, reseed = None, Drbg.refuse
    def instantiate(s, strength, p):
        check(s.own is None)
        s.own = Drbg.instantiate(s, strength, p)
        return s.own
    def exhausted(s, h, a):
        s.states[h] = None
        if h == s.own:
            s.states = [None] * len(s.states)
        check(False)
    def sub(s, strength, p):
        check(s.own is not None and strength <= s.state(s.own)[1] and 8 * len(p) <= s.d.p)
        strength = 256 if strength > 192 else 128 if strength <= 128 else 192
        m = s.generate(s.own, s.d.amount(0, strength), strength, b"")
        return s.store(s.d.m.instantiate(s.d.fits(m, strength), b"", p), strength)

class Rbg2(Drbg):
    limit = 2**17

class Xor(Rbg2):
    def rbg3_instantiate(s, strength, p):
        check(strength <= s.d.top)
        return s.instantiate(s.d.top, p)
    def rbg3(s, h, n, a):
        ES_bits = full(s.seed.R, s.C, n, 1)
        return xor(ES_bits, s.generate(h, n, s.d.top, a))

class Rs(Xor):
    def __init__(s, *a): Xor.__init__(s, *a); s.last = set()
    def rbg3_instantiate(s, strength, p):
        h = Xor.rbg3_instantiate(s, strength, p)
        s.last.discard(h)
        return h
    def step(s, h, a): s.reseed(h, a if s.purpose == 2 else s.seed.R.entropy(64, 1) + a)
    def rbg3(s, h, n, a):
        temp, total = b"", 0
        s.last.add(h)
        while total < n:
            s.step(h, a)
            temp += Drbg.generate(s, h, s.d.top, s.d.top, a)
            total, a = total + s.d.top, b""
        return temp[:up(n, 8)]
    def generate(s, h, n, strength, a):
        if h in s.last:
            s.step(h, a)
        out = Drbg.generate(s, h, n, strength, a)
        s.last.discard(h)
        return out

class Wrapper:
    def __init__(s, R, stops): s.R, s.stops, s.stopped = R, stops, False
    def call(s, code, a, b, c, X):
        if not s.stops:
            check(code not in (1, 3, 5) or not X)
            return s.R.call(code, a, b, c, X)
        if s.stopped:
            raise Status(-2)
        try:
            return s.R.call(code, a, b, c, X)
        except Status as e:
            s.stopped = e.args[0] == -2
            raise

class System:
    def __init__(s, faults=0.04): s.devices, s.layers, s.calls, s.results = [Sources(faults)], [], [], []
    def source(s, *a, **k): return Source(a[0], s.devices, *a[1:], **k)
    def entropy(s, d, method, full=False):
        kind = rng.choice([3] if d.seedlen else [1, 3] if full else [1, 1, 2, 3])
        return s.source(kind, C=cond() if kind == 2 else rng.choice([None, cond()]), method=method)
    def add(s, kind, d, k, seed, again, C=None, method=1):
        R = [Rbg1, Rbg2, Xor, Rs, Rs, Drbg][kind - 1](d, k, seed, again)
        R.C, R.purpose = C, 1 + (kind == 4)
        s.layers.append(f"{kind} {d.spec} {k} {seed.spec} {again.spec} {C.spec if C else '0 0 x'} {method}")
        s.devices.append(R)
        return len(s.devices) - 1
    def internal(s, kind, d=None):
        d, method = d or Design(rng.choice([1, 2, 4]) if kind == 5 else None), rng.choice([1, 2]) if kind == 2 else 1
        again = s.source(0) if kind == 2 and rng.random() < .2 else s.entropy(d, method, kind > 3)
        return s.add(kind, d, rng.randrange(1, 3), s.entropy(d, method), again, rng.choice([None, cond()]), method)
    def wrap(s, kind, device):
        s.layers.append(f"{kind} {device}")
        s.devices.append(Wrapper(s.devices[device], kind == 7))
    def tree(s, initial, nodes):
        first, chain = len(s.devices), []
        for i, (d, parent, again, a) in enumerate(nodes):
            chain.append([parent] + chain[parent] if i else [])
            ok = 0 <= again < i and (again in chain[i] or len(chain[i]) > 1 and chain[again][:1] == chain[i][1:2])
            s.devices.append(Drbg(d, 1, s.source(5, first + parent, a=a) if i else initial,
                                  initial if again == -1 else s.source(5, first + again, a=a) if ok else s.source(0)))
        s.layers.append(f"9 {initial.spec} " + many([f"{d.spec} {p} {r} {x(a)}" for d, p, r, a in nodes]))
    def call(s, device, code, a=0, b=0, c=0, X=b""):
        s.calls.append(f"{device} {code} {a} {b} {c} {x(X)}")
        try:
            if code == 8 and a == 2:
                s.devices[-2].states = [None] * len(s.devices[-2].states)
            elif code == 8:
                s.devices[-1].stopped = not a
            s.results.append(0 if code == 8 else s.devices[device].call(code, a, b, c, X))
        except Status as e:
            s.results.append(e.args[0])
    def start(s, device):
        R = s.devices[device]
        while isinstance(R, Wrapper):
            R = R.R
        s.call(device, 5, rng.choice([-1, R.d.top, 128]), X=text()) if isinstance(R, Xor) else \
            s.call(device, 1, rng.choice([R.d.top, R.d.top, 128, 129, 1]), X=text())
    def random(s, steps, admin=False):
        for _ in range(steps):
            device = rng.randrange(1, len(s.devices))
            R = getattr(s.devices[device], "R", s.devices[device])
            code = rng.choice([1, 2, 2, 2, 2, 2, 3, 3, 4, 5, 6, 7] + [6] * 6 * isinstance(R, Xor) + [7] * 4 * isinstance(R, Rbg1) + [8] * admin)
            strength = rng.choice([0, 112, 128, 128, 128, 128, 129, 192, 193, 256, 257])
            handle, n = rng.choice([0, 0, 0, 0, 0, 1, 2]), rng.choice([0, 1, 128, 256, 257, 1024, 1025, rng.randrange(700)])
            s.call(device, code, *{1: (strength, 0, 0), 5: (strength, 0, 0), 7: (strength, 0, 0), 4: (n, 1, -1),
                                   8: (rng.randrange(3), 0, 0)}.get(code, (handle, n, strength)), X=text(rng.choice([12, 12, 60])))
    def show(s):
        print("rbg", many(s.devices[0].answers), many(s.layers), many(s.calls), "=>", *s.results, *s.devices[0].log)

def examples():
    """Appendix B, with random entropy."""
    sha = lambda kind: Design(kind, 0, 256, 3)
    S = System(0)
    S.add(2, sha(2), 1, S.source(1), S.source(1))
    S.add(1, sha(2), 3, S.source(4, 1), S.source(0))
    for call in [(1, 1, 256, 0, 0, b"RBG2 42"), (1, 2, 0, 300, 256), (1, 3), (2, 1, 256, 0, 0, b"Device 7056"), (2, 2, 0, 64, 256),
                 (2, 7, 128, 0, 0, b"Sub-DRBG App 1"), (2, 7, 256, 0, 0, b"Sub-DRBG App 2"), (2, 2, 1, 64, 128),
                 (2, 2, 1, 64, 192), (2, 2, 2, 64, 256), (2, 2, 0, 8, 256), (2, 2, 2, 8, 256), (2, 1, 256)]:
        S.call(*call)
    S.show()
    S = System(0)
    S.add(3, sha(1), 1, S.source(1), S.source(1), Cond(1, 0))
    for call in [(1, 5, 256, 0, 0, b"RBG3(XOR)"), (1, 6, 0, 600), (1, 3)] + [(1, 6, 0, 8)] * 4:
        S.call(*call)
    S.show()
    S = System(0)
    S.add(4, Design(4, 2, 256, 3), 1, S.source(1), S.source(1))
    for call in [(1, 5, -1, 0, 0, b"RBG3(RS) 2024"), (1, 2, 0, 8, 256), (1, 6, 0, 600), (1, 2, 0, 8, 256), (1, 2, 0, 8, 256), (1, 3)]:
        S.call(*call)
    S.show()
    S = System(0)
    S.tree(S.source(3), [(Design(3, 1, 192), 0, -1, b""), (sha(2), 0, 0, b"")])
    for call in [(1, 1, 192, 0, 0, b"Root RBGC"), (2, 1, 256), (2, 1, 128, 0, 0, b"RBGC2 DRBG"), (1, 2, 0, 64, 192),
                 (2, 2, 0, 64, 128), (1, 3), (2, 3), (2, 2, 0, 64, 128)]:
        S.call(*call)
    S.show()

def limit(kind):
    """The example of 5.2.3, and a total of exactly 2^17 bits."""
    S = System(0)
    S.internal(kind, Design(2, 5, 256, 100, 2**17))
    for call in [(1, 1, 256), (1, 9, 0, 2**17 - 1, 256), (1, 2, 0, 9, 256), (1, 2, 0, 8, 256, b"a"), (1, 9, 0, 2**17 - 8, 256),
                 (1, 2, 0, 8, 256)]:
        S.call(*call)
    S.show()

def collection():
    S = [(rng.randrange(2), 8 * rng.randrange(1, 4), rng.randrange(1, 30), rng.randrange(1, 5)) for _ in range(rng.randrange(1, 4))]
    failed, requests, results = set(), [], []
    for _ in range(5):
        method, target, T = rng.choice([1, 2]), rng.choice([-1, -1, rng.randrange(len(S))]), []
        counts, now, ok = lambda i: method == 2 or S[i][0], set(failed), True
        for _ in range(rng.randrange(6)):
            i = target if target >= 0 and rng.random() < .9 else rng.randrange(len(S))
            r = rng.choice([1, 2] + [rng.randbytes(S[i][1] // 8)] * 8)
            ok &= target in (-1, i) and not (counts(i) and i in now)
            now |= {i} if r == 2 else set()
            T.append((i, r))
        used = [(i, r) for i, r in T if i not in now and r != 1]
        have = sum(Fraction(*S[i][2:]) for i, r in used if counts(i))
        n, fix = max(0, int(have) + rng.choice([-1, 0, 0, 1])), rng.randrange(4)
        requests.append(f"{n} {method} {target} " + many([f"{i} {r if r in (1, 2) else x(r)}" for i, r in T]) + f" {fix}")
        if ok:
            results += [-2 if all(i in now for i in range(len(S)) if counts(i)) else x(b"".join(r for i, r in used)) if have >= n else -1,
                        "b" + "".join(str(int(i in now)) for i in range(len(S)))]
            failed = now - {fix}
        else:
            results.append("fail")
    print("entropySources", many(["%d %d %d %d" % s for s in S]), many(requests), "=>", *results)

examples()
if len(sys.argv) > 3:
    [limit(kind) for kind in (2, 3, 4)]
for _ in range(int(sys.argv[2])):
    collection()
    C, m = cond(), rng.randbytes(rng.choice([0, 16, 48, rng.randrange(200)]))
    print("condition", C.spec, x(m), "=>", "fail" if C.kind == 5 and len(m) % 16 else x(C(m)))
    for f, name in (conditioned_input, "Get_conditioned_input"), (full_entropy_input, "Get_conditioned_full_entropy_input"):
        R, n, method, target = Sources(.1), rng.choice([0, 1, 8 * C.len, 8 * C.len + 1, rng.randrange(1500)]), rng.choice([1, 2]), rng.randrange(-1, 3)
        try:
            out = f(R, C, n, method, target)
            out = x(out) if f is conditioned_input else cut(out, n)
        except Status as e:
            out = e.args[0]
        print(name, C.spec, n, method, target, many(R.answers), "=>", out, *R.log)
    # One construction with entropy sources, which a failure terminates.
    S = System(.08)
    i = S.internal(rng.randrange(2, 6))
    S.wrap(rng.choice([7, 7, 8]), i)
    S.start(2); S.random(12, S.devices[2].stops); S.show()
    # RBG1, and RBGC with two sources.
    for kind in 1, 6:
        S = System()
        i = S.internal(rng.randrange(2, 6), Design(rng.choice([1, 2, 4]), top=256, i=2))
        seed = S.source(6 if isinstance(S.devices[1], Xor) and rng.random() < .8 else 4, i, a=text(), b=text())
        S.add(kind, Design(), 3, seed, S.source(5 * (kind == 6), i, a=text()))
        S.start(1); S.start(2); S.random(14); S.show()
    # A tree.
    S, n = System(.02), rng.randrange(1, 6)
    kind = rng.randrange(1, 6)
    if kind > 1:
        S.internal(kind, Design(rng.choice([1, 2, 4]), top=256, i=2))
    initial = S.source(3, C=rng.choice([None, cond()]), method=rng.choice([1, 2])) if kind == 1 else \
        S.source(rng.choice([4, 5]) if kind == 2 else 6, 1, a=text(), b=text())
    S.tree(initial, [(Design(), rng.randrange(i) if i else 0, rng.randrange(-2, n), text()) for i in range(n)])
    [S.start(i) for i in range(1, len(S.devices))]
    S.random(12); S.show()
    parents = [0] + [rng.randrange(i) for i in range(1, 7)]
    up_from = lambda i: [parents[i]] + up_from(parents[i]) if i else []
    print("MayReseed", Design().spec, many(parents), "=>", *("b" + "".join(str(int(
        j in up_from(i) or i > 0 < j and parents[i] > 0 and parents[j] == parents[parents[i]])) for j in range(7)) for i in range(7)))
    R, d, p = Sources(.1), Design(4, 2, 256, 2), text()
    D, calls, results = Drbg(d, 1, lambda n, s: R.entropy(n, 1), lambda n, s: R.entropy(n, 1)), [], []
    D.purpose = 2
    for code in range(7):
        last, handle, n = rng.randrange(2), rng.choice([0, 0, 0, 1]), rng.choice([8, 130, 1025])
        try:
            out, after = D.generate(handle, n, 256, b"", last) if code else D.instantiate(256, p), 0
        except Status as e:
            out, after = e.args[0], last
        if code:
            calls.append(f"{last} {handle} {n}")
            results += [out if out in (-1, -2) else cut(out, n), after]
    print("B.6.3", many(R.answers), d.spec, x(p), many(calls), "=>", *results, *R.log)
