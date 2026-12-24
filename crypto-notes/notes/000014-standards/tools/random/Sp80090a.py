#!/usr/bin/env python3
"""Sp80090a.py SEED COUNT: vectors on random inputs. The three mechanisms are compared with those of OpenSSL 3, if
its library is installed. The parts, the refusals and what OpenSSL lacks come from Python's integers and from the
algorithms in convert/Sp80090a.py, with the functions of section 9 below."""
import ctypes as C, ctypes.util, os, random, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../convert"))
from Sp80090a import Ctr, Hash, Hmac, x
rng = random.Random(int(sys.argv[1]))
b = lambda v, n: "b" + (format(v, f"0{n}b") if n else "")
cut = lambda s, n: x(s) if n % 8 == 0 else b(int.from_bytes(s) >> -n % 8, n)
state = lambda W: f"{x(W[0])} {x(W[1])} {W[2]}"
near = lambda n: rng.choice([n, n, n + 1, max(n - 1, 0), rng.randrange(n + 1)])
HASHES = {"SHA-1": "sha1", "SHA-224": "sha224", "SHA-256": "sha256", "SHA-384": "sha384", "SHA-512": "sha512",
          "SHA-512/224": "sha512_224", "SHA-512/256": "sha512_256", "SHA3-256": "sha3_256"}

class Drbg:
    """Lengths of strings are in bytes and limits in bits. A result is a list of the words to print."""
    def __init__(s, m, least, limits, k):
        s.m, s.least, s.states, s.queue, s.log, s.broken = m, least, [None] * k, [], [], False
        s.highest, s.pr, s.most, s.nonce, s.pers, s.add, s.bits, s.interval = limits
    def get(s, entropy, lo, p):
        s.log += [entropy, lo, s.most, p]
        e = s.queue.pop(0) if s.queue else -1
        return e if e in (-1, -2) or lo <= 8 * len(e) <= s.most else -1
    def find(s, i): return s.states[i] if i < len(s.states) else None
    def instantiate(s, n, want, p, pers, extra=None):
        if want > s.highest or p and not s.pr or 8 * len(pers) > s.pers:
            return -1
        strength = min(v for v in (112, 128, 192, 256) if v >= want)
        lo = s.least or strength
        e = s.get(strength, lo, p) if extra is None else s.get(strength * 3 // 2, lo + extra * strength // 8, p)
        if e in (-1, -2) or None not in s.states:
            return -2 if e == -2 else -1
        i = s.states.index(None)
        s.states[i] = [s.m.instantiate(e, n, pers), strength, p]
        return i
    def reseed(s, i, p, a):
        t = s.find(i)
        if not t or p and not t[2] or 8 * len(a) > s.add:
            return -1
        e = s.get(t[1], s.least or t[1], p)
        if e in (-1, -2):
            return e
        t[0] = s.m.reseed(t[0], e, a)
        return 0
    def generate(s, i, n, want, p, a, reseeds=True):
        t = s.find(i)
        if not t or n > s.bits or want > t[1] or 8 * len(a) > s.add or p and not t[2]:
            return -1
        due = t[0][2] > s.interval
        if due and not reseeds:
            s.states[i] = None
            return "fail"
        if reseeds and (due or p):
            if r := s.reseed(i, t[2], a):
                return r
            a = b""
        out, t[0] = s.m.generate(t[0], -(-n // 8), a)
        return cut(out, n)
    def perform(s, f, *args):
        r = -2 if s.broken else f(*args)
        s.broken, log, s.log = r == -2, s.log, []
        return log + [r]

def session(op, m, least, top):
    """Commands that keep close to the limits."""
    highest, k = rng.choice([112, 128, 192, 256]), rng.randrange(1, 4)
    limits = [highest, rng.randrange(4) > 0, least or 8 * rng.randrange(48, 60), 64, 8 * rng.randrange(top), 8 * rng.randrange(top),
              rng.randrange(600), rng.randrange(1, 4)]
    d, line, out = Drbg(m, least, limits, k), [op, *map(int, limits), k], []
    string = lambda n: rng.randbytes(rng.choice([0, n // 8, near(n // 8)]))
    for _ in range(30):
        if len(d.queue) < 2 and rng.randrange(8):
            e = rng.choice([-1, -2] + [rng.randbytes(limits[2] // 8)] * 30 + [rng.randbytes(near(highest // 8))] * 3)
            d.queue.append(e)
            line.append(e if e in (-1, -2) else x(e))
        c = rng.choice([1, 7] * (1 if d.states[0] else 12) + [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 6, 8] + [9] * 8 * d.broken)
        i, p, n = rng.choice([0, 0, 0, rng.randrange(k + 1)]), int(rng.randrange(4) == 0), near(limits[6])
        want = near(rng.choice([highest, highest, 112, 128, 192, 256])) if rng.randrange(3) == 0 else min(near(112), 112)
        if c in (1, 7):
            nonce, pers, extra = rng.randbytes(rng.randrange(9)), string(limits[4]), 0 if least else rng.choice([0, 4, 5])
            p = int(rng.randrange(6) > (0 if limits[1] else 4))
            line += [1, x(nonce), want, p, x(pers)] if c == 1 else [7, extra, want, p, x(pers)]
            out += d.perform(d.instantiate, nonce, want, p, pers) if c == 1 else d.perform(d.instantiate, b"", want, p, pers, extra)
        elif c == 2:
            line += [2, i, p, x(a := string(limits[5]))]
            out += d.perform(d.reseed, i, p, a)
        elif c in (3, 5):
            line += [c, i, n, want, p, x(a := string(limits[5]))]
            out += d.perform(d.generate, i, n, want, p, a, c == 3)
        elif c == 6:
            line, out = line + [6, i], out + [0 if i < k else -1]
            d.states[i:i + 1] = [None] * (i < k)
        elif c == 8:
            u = int(rng.randrange(6) == 0)
            line, out, d.broken = line + [8, 0, u], out + [-2 * u], d.broken or u
        else:
            line, d.states, d.broken = line + [9], [None] * k, False
    print(*line, "=>", *out)

def example(number):
    """Appendix B: the checks that each example makes, on the class above, with the flag set to each request."""
    m, least, k, limits, interval = {
        1: (Hash("sha1"), 0, 10, [128, 1, 1000, 32, 512, 512, 5000], 100000),
        2: (Hmac("sha256"), 0, 3, [256, 0, 1000, 0, 160, 0, 7500], 9999),
        3: (Ctr(128, 128, 1), 0, 5, [128, 1, 1000, 32, 800, 800, 4000], 100000),
        4: (Ctr(128, 128, 0), 256, 5, [128, 1, 256, 0, 256, 256, 4000], 100000)}[number]
    d, nonce = Drbg(m, least, limits + [interval], k), rng.choice([2**32 - 2, rng.getrandbits(32)])
    show = lambda: x(nonce.to_bytes(4) * (limits[3] > 0))
    string = lambda n: rng.randbytes(rng.choice([0, 3, near(n // 8)]))
    line, out = ["example", number, show()], []
    for step in range(40):
        if len(d.queue) < 2 and rng.randrange(8):
            e = rng.choice([-1, -2] + [rng.randbytes(least // 8 or rng.choice([48, 125]))] * 30 +
                           [rng.randbytes(near(n)) for n in (14, 16, 21, 24, 32, 36, 48, 125)])
            d.queue.append(e)
            line.append(e if e in (-1, -2) else x(e))
        c = rng.choice([1] * (2 if d.states[0] else 12) + [2, 2] * (number != 2) + [3] * 6 + [6, 10, 10])
        i, p = rng.choice([0, 0, rng.randrange(k + 1)]), int(rng.randrange(3) == 0)
        want = near(rng.choice([112, 112, 128, 192, 256]))
        if c == 1 or step < k + 2 and nonce % 2:
            pers, p, used = string(limits[4]), p if number == 1 else int(number > 2), []
            seed, m.instantiate = m.instantiate, lambda *a: used.append(1) or seed(*a)
            full, d.states = None not in d.states, d.states + [None]
            r = d.perform(d.instantiate, ((nonce + 1) % 2**32).to_bytes(4) * (limits[3] > 0), want, p, pers, 4 if number == 2 else None)
            m.instantiate, nonce = seed, (nonce + len(used)) % 2**32
            d.states.pop()
            line, out = line + [1, want, p, x(pers)], out + r[:-1] + [-1 if full and used else r[-1], show()]
        elif c == 2 or c == 3:
            a, n, p, t = string(limits[5]) * (number != 2), rng.choice([near(limits[6]), 0, 129, 161]), p * (number != 2), d.find(i)
            line += [2, i, p, x(a)] if c == 2 else [3, i, n, want, p, x(a)]
            kept, flag = list(d.states), t and t[2]
            if t:
                t[2] = p
            out += d.perform(d.reseed, i, p, a) if c == 2 else d.perform(d.generate, i, n, want, p, a, number != 2)
            d.states = kept
            if t:
                t[2] = flag
        elif c == 6:
            line, out = line + [6, i], out + [0 if i < k else -1]
            d.states[i:i + 1] = [None] * (i < k)
        elif t := d.find(i):
            t[0] = (*t[0][:2], count := near(interval + rng.randrange(2)))
            line += [10, i, count]
        if t := d.find(i):
            line, out = line + [11, i], out + [t[0][2], *t[1:]]
        d.broken = False
    print(*line, "=>", *out)

class Param(C.Structure):
    _fields_ = [("key", C.c_char_p), ("type", C.c_uint), ("data", C.c_void_p), ("size", C.c_size_t), ("out", C.c_size_t)]

def params(**values):
    kept = [C.c_uint(v) if isinstance(v, int) else C.create_string_buffer(v.encode() if isinstance(v, str) else v)
            for v in values.values()]
    kind = lambda k, v: (1 + (k != "use_derivation_function"), 4) if isinstance(v, int) else (4 + isinstance(v, bytes), len(v))
    a = (Param * (len(values) + 1))(*(Param(k.encode(), kind(k, v)[0], C.addressof(o), kind(k, v)[1], 2**64 - 1)
                                      for (k, v), o in zip(values.items(), kept)))
    a.kept = kept
    return a

def openssl(lib, op, name, strength, least, top, **how):
    """Instantiation, then requests with or without additional input, prediction resistance or a reseed."""
    new = lambda name, parent: C.c_void_p(lib.EVP_RAND_CTX_new(C.c_void_p(lib.EVP_RAND_fetch(None, name, None)), parent))
    size = C.c_size_t
    entropy = lambda: rng.randbytes(least // 8 or rng.randrange(strength // 8, 60))
    string = lambda: rng.randbytes(rng.choice([0, top, rng.randrange(top + 1)]))
    e, nonce, pers, interval = entropy(), rng.randbytes(0 if least else rng.randrange(strength // 16, 40)), string(), rng.randrange(1, 4)
    source = new(b"TEST-RAND", None)
    assert lib.EVP_RAND_instantiate(source, 0, 0, None, size(0), params(strength=256, test_entropy=e, test_nonce=nonce))
    d = new(name, source)
    # OpenSSL counts the seeding as the first of reseed_requests.
    assert lib.EVP_RAND_CTX_set_params(d, params(reseed_requests=interval + 1, **how))
    assert lib.EVP_RAND_instantiate(d, strength, 1, pers, size(len(pers)), None)
    call, count = [strength, least or strength, least or 480, 1], 1
    line = [op, strength, 1, call[2], 320, 8 * top, 8 * top, 1024, interval, 1, x(e), 1, x(nonce), strength, 1, x(pers)]
    out = call + [0]
    for _ in range(8):
        e, a, n, c = entropy(), string(), rng.choice([0, 16, 64, rng.randrange(129)]), rng.randrange(6)
        lib.EVP_RAND_CTX_set_params(source, params(test_entropy=e))
        if c < 2 or count > interval:
            line, out, count = line + [x(e)], out + call[:3] + [int(c > 0)], 1
        if c == 0:
            assert lib.EVP_RAND_reseed(d, 0, None, size(0), a, size(len(a)))
            line, out = line + [2, 0, 0, x(a)], out + [0]
        else:
            n, buffer = max(n, 1), C.create_string_buffer(129)
            assert lib.EVP_RAND_generate(d, buffer, size(n), strength, int(c == 1), a, size(len(a)))
            line, out, count = line + [3, 0, 8 * n, strength, int(c == 1), x(a)], out + [x(buffer.raw[:n])], count + 1
    print(*line, "=>", *out)

lib = C.CDLL(path) if (path := ctypes.util.find_library("crypto")) else None
lib = lib if hasattr(lib, "EVP_RAND_fetch") else None
if lib:
    lib.EVP_RAND_fetch.restype = lib.EVP_RAND_CTX_new.restype = C.c_void_p

for _ in range(int(sys.argv[2])):
    name, keylen, derive = rng.choice(list(HASHES)), rng.choice([128, 192, 256]), rng.randrange(2)
    if lib and name[3] == "-":
        strength = {"1": 128, "4": 192, "6": 256, "2": 256}[name[-1]] if name != "SHA-384" else 256
        digest = name.replace("SHA-", "SHA2-") if name != "SHA-1" else "SHA1"
        openssl(lib, f"DRBG-Hash-{name}", b"HASH-DRBG", strength, 0, 40, digest=digest)
        openssl(lib, f"DRBG-HMAC-{name}", b"HMAC-DRBG", strength, 0, 40, digest=digest, mac="HMAC")
        openssl(lib, f"DRBG-CTR{'-df' * derive} {keylen} 128", b"CTR-DRBG", keylen, 0 if derive else keylen + 128,
                keylen // 8 + 16, cipher=f"AES-{keylen}-CTR", use_derivation_function=derive)
    if "ONLY_OPENSSL" in os.environ:
        continue

    n = rng.randrange(1, 40)
    v, s = rng.getrandbits(n), near(n)
    t = rng.choice([0, 1, s, s + 1, rng.randrange(s + 1)])
    print(f"leftmost {b(v, n)} {s} =>", b(v >> n - s, s) if s <= n else "fail")
    print(f"rightmost {b(v, n)} {s} =>", b(v % 2**s, s) if s <= n else "fail")
    print(f"select {b(v, n)} {t} {s} =>", b((v >> n - s) % 2**(s + 1 - t), s + 1 - t) if 1 <= t <= s <= n else "fail")
    print(f"byte {x(bytes([v % 256]))} => {b(v % 256, 8)}\nto-integer {b(v, n)} => {v}\nto-integer {x(v.to_bytes(6))} => {v}")
    w = rng.choice([v, near(2**s), near(256**s)])
    print(f"binary-length {w} => {w.bit_length()}\noutput-strength {n} {s} => {min(n, s)}")
    print(f"to-strings {s} {w} =>", b(w, s) if w < 2**s else "fail", x(w.to_bytes(s)) if w < 256**s else "fail", b(w % 2**s, s))

    r, t, s = rng.choice([1, 2, 3, 5, 2**n, 2**n + 1, v + 1]), rng.randrange(1, 4), rng.choice([63, 64, 70])
    for op, most in (f"simple-discard {r}", r), (f"complex-discard {r} {t}", r**t):
        m = (most - 1).bit_length()
        cs = [rng.choice([most, 2**m - 1, rng.getrandbits(m)]) % 2**m for _ in range(4)] + [most - 1]
        c = next(c for c in cs if c < most)
        print(op, "b" + "".join(b(c, m)[:0:-1] for c in cs), "=>", *([c] if op[0] == "s" else (c // r**i % r for i in range(t))))
    c = rng.getrandbits(m := (r - 1).bit_length() + s)
    print(f"simple-modular {r} {s} b{b(c, m)[:0:-1]} =>", c % r if s >= 64 else "fail")
    print(f"shifted {-n} {t} {(a := near(n + t))} =>", a - n if a <= n + t else "fail")

    h, m, string = Hash(HASHES[name]), Hmac(HASHES[name]), lambda: rng.randbytes(rng.choice([0, 1, rng.randrange(70)]))
    e, nonce, a, n, count = string(), string(), string(), rng.choice([0, 1, 8 * m.L, 8 * m.L + 1, rng.randrange(900)]), near(3)
    V = rng.choice([rng.randbytes(h.seedlen), b"\xff" * h.seedlen])
    print(f"Hash_df-{name} {x(e)} {n - n % 8} => {x(h.df(e, n // 8))}\nHashgen-{name} {n} {x(V)} => {cut(h.gen(-(-n // 8), V), n)}")
    print(f"HMAC-update-{name} {x(e)} {x(V[:m.L])} {x(V[-m.L:])} =>", *map(x, m.update(e, V[:m.L], V[-m.L:])))
    ctr_len = rng.choice([4, 5, 32, 127, 128, rng.randrange(4, 129)])
    g = Ctr(keylen, ctr_len, derive)
    ones = lambda: (rng.getrandbits(128) | 2**rng.choice([ctr_len, 128, 0]) - 1 & -rng.choice([1, 2, 4])).to_bytes(16)
    for op, f, W in ((f"Hash-@-{name}", h, (V, rng.randbytes(h.seedlen), count)), (f"HMAC-@-{name}", m, (V[:m.L], V[-m.L:], count)),
                     (f"CTR-@ {keylen} {ctr_len}", g, (ones(), rng.randbytes(g.k), count))):
        flag, raw = [derive] * (f is g), f is g and not derive
        if raw:
            e, a = rng.randbytes(g.seedlen), rng.randbytes(rng.choice([0, near(g.seedlen)]))
        fits = not raw or len(a) <= g.seedlen
        print(op.replace("@", "instantiate"), x(e), *[x(nonce)] * (not raw), x(a), "=>", state(f.instantiate(e, nonce, a)) if fits else "fail")
        print(op.replace("@", "reseed"), *flag, state(W), x(e), x(a), "=>", state(f.reseed(W, e, a)) if fits else "fail")
        out, W1 = f.generate(W, -(-n // 8), a) if fits else (b"", W)
        print(op.replace("@", "generate"), *flag, 3, state(W), n, x(a), "=>", f"{cut(out, n)} {state(W1)}" if fits and count <= 3 else "fail")
    K, V, s, n = rng.randbytes(g.k), ones(), rng.randbytes(g.seedlen), near(64)
    print(f"increment {keylen} {ctr_len} {x(V)} => {x(g.inc(V))}\nCTR-update {keylen} {ctr_len} {x(s)} {x(K)} {x(V)} =>", *map(x, g.update(s, K, V)))
    print(f"BCC {keylen} {x(K)} {x(s)} =>", x(g.bcc(K, s)) if len(s) % 16 == 0 else "fail")
    print(f"df-pad {keylen} {x(e)} => {x(e + bytes(-len(e) % 16))}\npadded {keylen} {x(a)} =>", x(a.ljust(g.seedlen, b'\0')) if len(a) <= g.seedlen else "fail")
    print(f"Block_Cipher_df {keylen} {x(e)} {8 * n} =>", x(g.df(e, n)) if n <= 64 else -1)

    for number in range(1, 5):
        example(number)
    session(f"DRBG-Hash-{name}", h, 0, 20)
    session(f"DRBG-HMAC-{name}", m, 0, 20)
    if ctr_len > 4:
        session(f"DRBG-CTR{'-df' * derive} {keylen} {ctr_len}", g, 0 if derive else keylen + 128, 33)
