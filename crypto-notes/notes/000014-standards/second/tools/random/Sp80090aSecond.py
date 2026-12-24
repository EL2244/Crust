#!/usr/bin/env python3
"""Sp80090aSecond.py SEED COUNT: random scripts of calls, computed with hashlib, hmac and the AES of the package
cryptography. Strings are Python strings of 0 and 1."""
import hashlib, hmac, random, sys
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
rng = random.Random(int(sys.argv[1]))
raw = lambda s: int(s or "0", 2).to_bytes(len(s) // 8)
bits = lambda b: "".join(f"{c:08b}" for c in b)
num = lambda x, n: format(x % 2**n, f"0{n}b") if n else ""
show = lambda s: "b" + s if len(s) % 8 else "x" + raw(s).hex()
rand = lambda n: num(rng.getrandbits(n), n)
xor = lambda s, t: num(int(s, 2) ^ int(t, 2), len(s))
HASHES = {"SHA-1": ("sha1", 440), "SHA-224": ("sha224", 440), "SHA-512/224": ("sha512_224", 440),
          "SHA-256": ("sha256", 440), "SHA-512/256": ("sha512_256", 440), "SHA-384": ("sha384", 888),
          "SHA-512": ("sha512", 888)}

class Hash:
    def __init__(s, name):
        s.name, s.seedlen = HASHES[name]
    def h(s, m): return bits(hashlib.new(s.name, raw(m)).digest())
    def df(s, m, n): return "".join(s.h(num(i, 8) + num(n, 32) + m) for i in range(1, -(-n // len(s.h(""))) + 1))[:n]
    def seed(s, m):
        V = s.df(m, s.seedlen)
        return V, s.df("0" * 8 + V, s.seedlen)
    def instantiate(s, e, n, p): return s.seed(e + n + p)
    def reseed(s, w, e, a): return s.seed(num(1, 8) + w[0] + e + a)
    def generate(s, w, count, n, a):
        V, C = w
        if a:
            V = num(int(V, 2) + int(s.h(num(2, 8) + V + a), 2), s.seedlen)
        out = "".join(s.h(num(int(V, 2) + i, s.seedlen)) for i in range(n // 160 + 1))[:n]
        return out, (num(int(V, 2) + int(s.h(num(3, 8) + V), 2) + int(C, 2) + count, s.seedlen), C)

class Hmac:
    def __init__(s, name):
        s.name = HASHES[name][0]
    def mac(s, K, m): return bits(hmac.digest(raw(K), raw(m), s.name))
    def update(s, x, K, V):
        for i in range(1 + bool(x)):
            K = s.mac(K, V + num(i, 8) + x)
            V = s.mac(K, V)
        return K, V
    def instantiate(s, e, n, p):
        L = hashlib.new(s.name).digest_size
        return s.update(e + n + p, bits(bytes(L)), bits(b"\1" * L))
    def reseed(s, w, e, a): return s.update(e + a, *w)
    def generate(s, w, count, n, a):
        (K, V), out = s.update(a, *w) if a else w, ""
        while len(out) < n:
            V = s.mac(K, V)
            out += V
        return out[:n], s.update(a, K, V)

def aes(K, x, mode=modes.ECB()):
    return bits(Cipher(algorithms.AES(raw(K)), mode).encryptor().update(raw(x)))

class Ctr:
    def __init__(s, keylen, use_df, c):
        s.keylen, s.seedlen, s.use_df, s.c = keylen, keylen + 128, use_df, c
    def df(s, m, n):
        S = num(len(m) // 8, 32) + num(n // 8, 32) + m + "1"
        S += "0" * (-len(S) % 128)
        t = "".join(aes(bits(range(s.keylen // 8)), num(i, 32) + "0" * 96 + S, modes.CBC(bytes(16)))[-128:] for i in range(3))
        return aes(t[:s.keylen], "0" * 512, modes.CBC(raw(t[s.keylen:s.seedlen])))[:n]
    def stream(s, K, V, n):
        m = -(-n // 128)
        Vs = [V[:128 - s.c] + num(int(V, 2) + i, s.c) for i in range(m + 1)]
        return aes(K, "".join(Vs[1:]))[:n], Vs[-1]
    def update(s, x, K, V):
        t = xor(s.stream(K, V, s.seedlen)[0], x)
        return t[:s.keylen], t[s.keylen:]
    def mix(s, e, x): return s.df(e + x, s.seedlen) if s.use_df else xor(e, x.ljust(s.seedlen, "0"))
    def instantiate(s, e, n, p): return s.update(s.mix(e + n, p), "0" * s.keylen, "0" * 128)
    def reseed(s, w, e, a): return s.update(s.mix(e, a), *w)
    def generate(s, w, count, n, a):
        x = "0" * s.seedlen
        if a:
            x = s.df(a, s.seedlen) if s.use_df else a.ljust(s.seedlen, "0")
            w = s.update(x, *w)
        out, V = s.stream(*w, n)
        return out, s.update(x, w[0], V)

class Status(Exception): pass

class Drbg:
    """The functions of sections 9 and 11. Appendix B changes the texts and the checks that its examples leave out."""
    def __init__(s, m, top, pr, maxlen, maxp, maxa, maxn, interval, k, example=None, nonce=0, skip=0):
        s.__dict__.update(locals())
        s.states, s.queue, s.out, s.broken = [None] * k, [], [], False
        s.fixed = getattr(m, "use_df", True) is False
    def check(s, bad, text):
        if bad:
            raise Status("x" + text.encode().hex() if s.example else "-1")
    def entropy(s, strength, pr, more=1):
        lo = s.m.seedlen if s.fixed else int(strength * more)
        s.out += [int(strength * more), lo, s.maxlen, pr]
        e = s.queue.pop(0) if s.queue else 1
        if e == 2:
            raise Status("x" + b"hard".hex() if s.example else "-2")
        s.check(e == 1 or not lo <= len(e) <= s.maxlen, "soft")
        return e
    def state(s, h):
        s.check(h >= s.k or not s.states[h], f"State not available for the {'' if s.example == 1 else 'indicated '}state_handle")
        return s.states[h]
    def instantiate(s, req, flag, p, nonce):
        s.check(req > s.top, "Invalid requested_instantiation_security_strength")
        s.check(flag and not s.pr and not s.example, "")
        s.check(len(p) > s.maxp, "Personalization_string too long")
        strength = min(x for x in (112, 128, 192, 256) if x >= req)
        e = s.entropy(strength, {2: 0, 3: 1, 4: 1}.get(s.example, flag), 1.5 if s.example == 2 else 1)
        if s.example:
            s.nonce += s.example != 4
            nonce = num(s.nonce, 32) if s.example % 2 else ""
        s.check(None not in s.states, "No unused internal state")
        h = s.states.index(None)
        s.states[h] = dict(w=s.m.instantiate(e, nonce, p), count=1, strength=strength, flag=flag)
        return h
    def reseed(s, h, pr, a):
        t = s.state(h)
        s.check(pr and not t["flag"] and not s.example, "")
        s.check(len(a) > s.maxa, "additional_input too long")
        t["w"], t["count"] = s.m.reseed(t["w"], s.entropy(t["strength"], 1 if s.example in (3, 4) else pr), a), 1
        return 0
    def generate(s, h, n, strength, pr, a, reseeds=True):
        t = s.state(h)
        s.check(n > s.maxn, "Too many bits requested")
        s.check(strength > t["strength"], "Invalid requested_security_strength")
        s.check(len(a) > s.maxa, "additional_input too long")
        s.check(pr and not t["flag"] and not s.example, "")
        if s.example == 2:
            s.check(t["count"] >= s.interval, "DRBG can no longer be used. A new instantiation is required")
        elif t["count"] > s.interval and not reseeds:
            s.states[h] = None
            raise Status("-3")
        elif reseeds and (pr or t["count"] > s.interval):
            s.reseed(h, pr if s.example else max(pr, t["flag"]), a)
            a = ""
        out, t["w"] = s.m.generate(t["w"], t["count"], n, a)
        t["count"] += 1
        return show(out)
    def uninstantiate(s, h):
        if h >= s.k:
            raise Status("-1")
        s.states[h] = None
        return 0
    def call(s, f, *args, guard=True):
        try:
            if guard and s.broken:
                raise Status("-2")
            s.out.append(f(*args))
        except Status as e:
            s.out.append(e.args[0])
            s.broken |= e.args[0] == "-2"

def script(d, unit, maxnonce, steps=14):
    near = lambda n: max(0, rng.choice([0, n, n, n + unit, n - unit, rng.randrange(n + 1) // unit * unit]))
    line = []
    for step in range(steps):
        for _ in range(len(d.queue) < 1 and rng.random() < .93):
            e = rng.choice([1, 2, rand(near(d.maxlen)), rand(rng.choice([112, 128, 168, 192, 256, 384]))] + [rand(d.maxlen)] * 9)
            d.queue.append(e)
            line += [0, e if e in (1, 2) else show(e)]
        h, pr = rng.choice([0, 0, 0, 0, 1, d.k - 1, d.k]), int(rng.random() < .3)
        a, strength = rand(near(d.maxa)), rng.choice([0, 100, 112, 112, 113, 128, 129, 192, 193, 256, 257])
        n = rng.choice([0, 1, 128, 160, 161, 256, 300, d.maxn, d.maxn + 1])
        c = 1 if step == 0 else rng.choice([1, 1, 2, 3, 3, 3, 3, 3, 3, 4] + [5, 5, 6 if d.broken else 7] * (not d.example))
        if d.example == 2:
            c, pr, a = 3 if c == 2 else c, 0, ""
        if c == 1:
            p, nonce, pr = rand(near(d.maxp)), rand(min(maxnonce, near(maxnonce))), rng.randrange(2)
            line += [1, strength, pr, show(p), show(nonce)]
            d.call(d.instantiate, strength, pr, p, nonce)
            for t in filter(None, d.states):
                t["count"] += d.skip
        elif c == 2:
            line += [2, h, pr, show(a)]
            d.call(d.reseed, h, pr, a)
        elif c == 3:
            line += [3, h, n, strength, pr, show(a)]
            d.call(d.generate, h, n, strength, pr, a)
        elif c == 4:
            line += [4, h]
            d.call(d.uninstantiate, h, guard=False)
        elif c == 5:
            line += [5, h, n, strength, pr, show(a)]
            d.call(d.generate, h, n, strength, pr, a, False)
        elif c == 6:
            line += [6]
            d.states, d.broken = [None] * d.k, False
        else:
            known = rng.randrange(4) // 3
            line += [7, 0, known]
            d.out.append(-2 * known)
            d.broken |= known == 1
    return " ".join(map(str, line)) + " => " + " ".join(map(str, d.out))

for _ in range(int(sys.argv[2])):
    name, keylen, c = rng.choice(list(HASHES)), rng.choice([128, 192, 256]), rng.choice([4, 5, 32, 127, 128])
    for op, m in ((f"Hash_DRBG-{name}", Hash(name)), (f"HMAC_DRBG-{name}", Hmac(name)),
                  (f"CTR_DRBG-df-AES-{keylen}", Ctr(keylen, True, c)), (f"CTR_DRBG-AES-{keylen}", Ctr(keylen, False, c))):
        fixed = op.startswith("CTR_DRBG-AES")
        top, pr, k, interval = rng.choice([112, 128, 192, 256, 256]), int(rng.random() < .8), rng.choice([1, 2, 3]), rng.choice([1, 2, 3])
        lens = [m.seedlen, 0, m.seedlen - rng.randrange(2), m.seedlen - rng.randrange(2)] if fixed else [256 + 8 * rng.randrange(9), 64, 72, 80]
        d = Drbg(m, top, pr, lens[0], lens[2], lens[3], rng.choice([400, 512]), interval, k)
        print(op, top, pr, *lens, d.maxn, interval, c, k, script(d, 1 if fixed else 8, lens[1]))
    for ex, m, top, lens, k in ((1, Hash("SHA-1"), 128, (1000, 512, 512, 5000, 100000), 10),
                                (2, Hmac("SHA-256"), 256, (1000, 160, 0, 7500, 10000), 3),
                                (3, Ctr(128, True, 128), 128, (1000, 800, 800, 4000, 100000), 5),
                                (4, Ctr(128, False, 128), 128, (256, 256, 256, 4000, 100000), 5)):
        nonce, skip = rng.choice([2**32 - 2, rng.getrandbits(32)]), rng.choice([0, lens[4] - 3, lens[4] - 2])
        steps = rng.choice([6, 14, 5 * k])
        print(f"B.{ex}", nonce, skip, script(Drbg(m, top, 1, *lens, k, ex, nonce, skip), 1 if ex == 4 else 8, 0, steps))
    H, x, E = Hash(name), rand(8 * rng.randrange(150)), Ctr(keylen, True, c)
    n = rng.choice([0, 1, 440, 888, rng.randrange(2000)])
    print(f"Hash_df-{name} {show(x)} {n} => {show(H.df(x, n))}")
    w, count = (rng.choice(["1" * H.seedlen, rand(H.seedlen)]), rand(H.seedlen)), rng.choice([2**48, rng.getrandbits(48)])
    out, (V, C) = H.generate(w, count, n, x)
    print(f"Hash_DRBG_Generate-{name} {2**48} {show(w[0])} {show(w[1])} {count} {n} {show(x)} =>", show(out), show(V), show(C), count + 1)
    n = rng.choice([0, 8, 512, 520, 8 * rng.randrange(64)])
    print(f"Block_Cipher_df-AES-{keylen} {show(x)} {n} =>", show(E.df(x, n)) if n <= 512 else "fail")
    x, K, V = rand(E.seedlen), rand(keylen), rand(128 - c) + num(rng.choice([-1, -2, -3, rng.getrandbits(c)]), c)
    print(f"CTR_DRBG_Update-AES-{keylen} {c} {show(x)} {show(K)} {show(V)} =>", *map(show, E.update(x, K, V)))
    V = rand(rng.randrange(1, 20))
    b = rng.randrange(1, len(V) + 1)
    a = rng.randrange(1, b + 1)
    print(f"parts b{V} {a} {b} => b{V[:a]} b{V[-a:]} b{V[a - 1:b]}\ninteger b{V} => {int(V, 2)}")
    B, n = rng.randbytes(rng.randrange(9)), rng.randrange(5)
    x = rng.choice([2**n - 1, 2**n, 256**n - 1, 256**n, rng.randrange(256**n)])
    print(f"integer x{B.hex()} => {int.from_bytes(B)}\nstring {x} {n} => {x.bit_length()}",
          "b" + num(x, n) if x < 2**n else "fail", "x" + x.to_bytes(n).hex() if x < 256**n else "fail")
    r, t, sec = rng.choice([1, 2, 3, 256, 257, rng.randrange(1, 2**70)]), rng.randrange(1, 5), rng.choice([63, 64, 65])
    for op, top in (f"simpleDiscard {r}", r), (f"complexDiscard {r} {t}", r**t):
        m = (top - 1).bit_length()
        cs = [rng.choice([top - 1, top % 2**m, rng.getrandbits(m)]) for _ in range(rng.randrange(4))]
        c0 = next((c for c in cs if c < top), None)
        want = ["fail"] if c0 is None else [c0] if op[0] == "s" else [c0 // r**i % r for i in range(t)]
        print(op, *("b" + num(c, m)[::-1] for c in cs), "=>", *want)
    x = rand((r - 1).bit_length() + sec)
    print(f"simpleModular {r} {sec} b{x} =>", int(x[::-1], 2) % r if sec >= 64 else "fail")
