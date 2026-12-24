#!/usr/bin/env python3
"""Fips204Second.py SEED COUNT: vectors on random inputs. Keys and signatures are compared with the package
cryptography, if it is installed, and the XOFs with hashlib. No outside implementation exposes the other
functions, so they are computed here from the mathematics that the text gives for them."""
import hashlib, itertools, random, sys
rng, count = random.Random(int(sys.argv[1])), int(sys.argv[2])
try:
    from cryptography.hazmat.primitives.asymmetric import mldsa
except ImportError:
    mldsa = None

q = 2**23 - 2**13 + 1
SETS = {44: (39, 128, 2**17, (q - 1) // 88, 4, 4, 2, 80), 65: (49, 192, 2**19, (q - 1) // 32, 6, 5, 4, 55),
        87: (60, 256, 2**19, (q - 1) // 32, 8, 7, 2, 75)}
x = lambda s: "x" + bytes(s).hex()
b = lambda s: "b" + "".join(map(str, s))
a = lambda *fs: x(b"".join((c % 2**32).to_bytes(4, "little") for f in fs for c in f))
out = lambda op, *v: print("second." + op, *v)
number = lambda lo, hi: rng.choice([rng.randint(lo, hi), rng.randint(lo, hi), lo, hi])
poly = lambda lo=0, hi=q - 1: [number(lo, hi) for _ in range(256)]
polys = lambda n, *r: [poly(*r) for _ in range(n)]
H = lambda s, n: hashlib.shake_256(s).digest(n)
G = lambda s, n: hashlib.shake_128(s).digest(n)
bits = lambda s: [c >> j & 1 for c in s for j in range(8)]
centred = lambda m, n: (m + (n - 1) // 2) % n - (n - 1) // 2
pack = lambda c, f: sum(v << c * i for i, v in enumerate(f)).to_bytes(32 * c, "little")
unpack = lambda c, s: [int.from_bytes(s, "little") >> c * i & (1 << c) - 1 for i in range(256)]
spack = lambda lo, hi, fs: b"".join(pack((lo + hi).bit_length(), [hi - v for v in f]) for f in fs)
rev = lambda i: int(format(i, "08b")[::-1], 2)
roots = [pow(1753, 2 * rev(i) + 1, q) for i in range(256)]
first = lambda g: list(itertools.islice(g, 256))

def ntt(f):
    values = []
    for r in roots:
        v = 0
        for c in reversed(f):
            v = (v * r + c) % q
        values.append(v)
    return values

def uniform(seed):
    s = G(seed, 1200)
    return first(z for i in range(0, 1200, 3) if (z := int.from_bytes(s[i:i + 3], "little") % 2**23) < q)

half = lambda eta, n: {2: 2 - n % 5 if n < 15 else None, 4: 4 - n if n < 9 else None}[eta]
bounded = lambda eta, seed: first(z for c in H(seed, 600) for n in (c % 16, c // 16) if (z := half(eta, n)) is not None)

def ball(tau, seed):
    s, c = H(seed, 400), [0] * 256
    rest = iter(s[8:])
    for i, sign in zip(range(256 - tau, 256), bits(s[:8])):
        j = next(j for j in rest if j <= i)
        c[i], c[j] = c[j], 1 - 2 * sign
        # The two assignments are made in order, so c[j] keeps the sign when j = i.
    return c

def decompose(g, r):
    r0 = centred(r, 2 * g)
    return (0, r0 - 1) if r - r0 == q - 1 else ((r - r0) // (2 * g), r0)

def hint(k, n):
    places = set(rng.sample(range(256 * k), n))
    return [int(i in places) for i in range(256 * k)]

def hint_pack(k, omega, h):
    rows = [[j for j in range(256) if h[256 * i + j]] for i in range(k)]
    return bytes(sum(rows, [])).ljust(omega, b"\0") + bytes(itertools.accumulate(map(len, rows)))

def hint_unpack(k, omega, y):
    """A string is accepted if and only if it is the encoding of the hint that it describes."""
    ends = [0, *y[omega:]]
    h = [int(j in y[ends[i]:ends[i + 1]]) for i in range(k) for j in range(256)]
    return b(h) if sum(h) <= omega and hint_pack(k, omega, h) == y else "fail"

out("zetas =>", a([0] + [pow(1753, rev(i), q) for i in range(1, 256)]))
for m in range(256):
    out("BitRev8", m, "=>", rev(m))
for _ in range(count):
    n, m, s = rng.randint(1, 40), rng.randint(-2**40, 2**40), rng.randbytes(rng.randrange(300))
    out("bitlen", 2**n + (d := rng.randint(-1, 1)), "=>", (2**n + d).bit_length())
    for v, k in ((m, n), (m, q), (n // 2, n), (n // 2 + 1, n)):
        out("modPM", v, k, "=>", centred(v, k))
    w = [poly(-(t := rng.choice([9, q // 2, 2 * q])), rng.choice([9, t])) for _ in range(2)]
    out("norm", a(*w), "=>", max(abs(c) for f in w for c in f), max(abs(centred(c, q)) for f in w for c in f),
        a(*([c % q for c in f] for f in w)))
    out("H", x(s), n, "=>", x(H(s, n)))
    out("H", b(bits(s)), n, "=>", x(H(s, n)))
    out("G", x(s), n, "=>", x(G(s, n)))
    for name, f in ("H", H), ("G", G):
        whole = f(s, 3 * n + 170)
        out(name + ".incremental", x(s[:n]), x(s[n:]), n, 170, 2 * n, "=>", x(whole[:n]), x(whole[n:n + 170]), x(whole[n + 170:]))
    y = [rng.randrange(2) for _ in range(n)]
    value = sum(c << i for i, c in enumerate(y))
    out("IntegerToBits", abs(m), n, "=>", b(abs(m) >> i & 1 for i in range(n)))
    out("BitsToInteger", b(y), "=>", value)
    out("IntegerToBytes", abs(m), n % 8, "=>", x((abs(m) % 256**(n % 8)).to_bytes(n % 8, "little")))
    out("BitsToBytes", b(y), "=>", x(value.to_bytes(-(-n // 8), "little")))
    out("BytesToBits", x(s), "=>", b(bits(s)))
    for z in rng.randrange(2**24), rng.choice([0, 2**23]) + rng.choice([q - 1, q, 2**23 - 1, 0]):
        out("CoeffFromThreeBytes", x(z.to_bytes(3, "little")), "=>", z % 2**23 if z % 2**23 < q else "fail")
    lo, hi = rng.randint(1, 2**rng.randrange(12)), rng.randint(1, 2**rng.randrange(12))
    f, g, c = poly(0, hi), poly(-lo, hi), (lo + hi).bit_length()
    out("SimpleBitPack", a(f), hi, "=>", x(pack(hi.bit_length(), f)))
    out("BitPack", a(g), lo, hi, "=>", x(spack(lo, hi, [g])))
    out("SimpleBitUnpack", x(v := rng.randbytes(32 * hi.bit_length())), hi, "=>", a(unpack(hi.bit_length(), v)))
    out("BitUnpack", x(v := rng.randbytes(32 * c)), lo, hi, "=>", a([hi - t for t in unpack(c, v)]))
    for r in number(0, q - 1), 8192 * rng.randrange(1023) + rng.randint(4095, 4097):
        out("Power2Round", r, "=>", (r - centred(r, 8192)) // 8192, centred(r, 8192))
    m = number(-2**31 * q, 2**31 * q)
    out("MontgomeryReduce", m, "=>", (m - m * pow(q, -1, 2**32) % 2**32 * q) // 2**32)
for _ in range(count // 10 + 1):
    f, g, u, v, M = poly(), poly(), polys(2), polys(2), polys(6)
    add, mul = (lambda f, g: [(s + t) % q for s, t in zip(f, g)]), (lambda f, g: [s * t % q for s, t in zip(f, g)])
    out("NTT", a(f), "=>", a(ntt(f)))
    out("NTTinv", a(ntt(g)), "=>", a(g))
    out("AddNTT", a(f), a(g), "=>", a(add(f, g)))
    out("MultiplyNTT", a(f), a(g), "=>", a(mul(f, g)))
    out("AddVectorNTT 2", a(*u), a(*v), "=>", a(*map(add, u, v)))
    out("ScalarVectorNTT 2", a(f), a(*v), "=>", a(*(mul(f, t) for t in v)))
    out("MatrixVectorNTT 3 2", a(*M), a(*v), "=>", a(*(add(mul(M[2 * i], v[0]), mul(M[2 * i + 1], v[1])) for i in range(3))))
    out("RejNTTPoly", x(s := rng.randbytes(34)), "=>", a(uniform(s)))

for name, (tau, lam, g1, g2, k, l, eta, omega) in SETS.items():
    p, m, c = f"ML-DSA-{name}.", (q - 1) // (2 * g2), g1.bit_length()
    for n in range(16):
        out(p + "CoeffFromHalfByte", n, "=>", "fail" if half(eta, n) is None else half(eta, n))
    for _ in range(count):
        for r in number(0, q - 1), (g2 * rng.randrange(2 * m + 1) + rng.randint(-1, 1)) % q, q - 1 - g2 + rng.randint(-1, 1):
            r1, r0 = decompose(g2, r)
            out(p + "Decompose", r, "=>", r1, r0, r1, r0, r1, (r1 + (1 if r0 > 0 else -1)) % m)
            z = rng.randint(-g2, g2) % q
            out(p + "MakeHint", z, r, "=>", int(r1 != decompose(g2, (r + z) % q)[0]))
        y = hint_pack(k, omega, h := hint(k, number(0, omega)))
        out(p + "HintBitPack", b(h), "=>", x(y))
        i = rng.randrange(omega + k)
        for t in y[i], (y[i] + 1) % 256, (y[i] - 1) % 256, y[i - 1], omega, omega + 1:
            out(p + "HintBitUnpack", x(z := y[:i] + bytes([t]) + y[i + 1:]), "=>", hint_unpack(k, omega, z))
    rho, K, tr, ct = map(rng.randbytes, (32, 32, 64, lam // 4))
    t1, s1, s2, t0 = polys(k, 0, 1023), polys(l, -eta, eta), polys(k, -eta, eta), polys(k, -4095, 4096)
    z, h, w1 = polys(l, 1 - g1, g1), hint(k, omega - 1), polys(k, 0, m - 1)
    pk = rho + b"".join(pack(10, f) for f in t1)
    sk = rho + K + tr + spack(eta, eta, s1 + s2) + spack(4095, 4096, t0)
    sig = ct + spack(g1 - 1, g1, z) + hint_pack(k, omega, h)
    out(p + "pkEncode", x(rho), a(*t1), "=>", x(pk))
    out(p + "pkDecode", x(pk), "=>", x(rho), a(*t1))
    out(p + "skEncode", x(rho), x(K), x(tr), a(*s1), a(*s2), a(*t0), "=>", x(sk))
    out(p + "skDecode", x(sk), "=>", x(rho), x(K), x(tr), a(*s1), a(*s2), a(*t0))
    out(p + "sigEncode", x(ct), a(*z), b(h), "=>", x(sig))
    out(p + "sigDecode", x(sig), "=>", x(ct), a(*z), b(h))
    out(p + "sigDecode", x(sig[:-1] + b"\xff"), "=>", x(ct), a(*z), "fail")
    out(p + "w1Encode", a(*w1), "=>", x(b"".join(pack((m - 1).bit_length(), f) for f in w1)))
    out(p + "SampleInBall", x(ct), "=>", a(ball(tau, ct)))
    out(p + "RejBoundedPoly", x(tr + K[:2]), "=>", a(bounded(eta, tr + K[:2])))
    s = [bounded(eta, tr + r.to_bytes(2, "little")) for r in range(l + k)]
    out(p + "ExpandS", x(tr), "=>", a(*s[:l]), a(*s[l:]))
    mu = rng.choice([rng.randrange(2**16), 2**16 - 2])
    out(p + "ExpandMask", x(tr), mu, "=>",
        a(*([g1 - t for t in unpack(c, H(tr + ((mu + r) % 2**16).to_bytes(2, "little"), 32 * c))] for r in range(l))))
    if name == 65:
        out(p + "ExpandA", x(rho), "=>", *(a(*(uniform(rho + bytes([s, r])) for s in range(l))) for r in range(k)))
    out(p + "KeyGen fail => fail")
    out(p + "Sign", x(sk), "b1 x fail => fail")
    out(p + "Sign", x(sk), "b1", x(bytes(256)), "0 => fail")
    out(p + "HashSign", x(sk), "b1 x 1 fail => fail")
    out(p + "HashSign", x(sk), "b1", x(bytes(256)), "1 0 => fail")
    out(p + "Verify", x(pk), "b1", x(sig), x(bytes(256)), "=> 0")
    out(p + "HashVerify", x(pk), "b1", x(sig), x(bytes(256)), "1 => 0")
    if mldsa:
        key = getattr(mldsa, f"MLDSA{name}PrivateKey").from_seed_bytes(rho)
        M, ctx = rng.randbytes(rng.randrange(200)), rng.randbytes(number(0, 255))
        out(p + "Verify", x(key.public_key().public_bytes_raw()), x(M), x(key.sign(M, ctx)), x(ctx), "=> 1")
