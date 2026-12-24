#!/usr/bin/env python3
"""Fips204.py SEED COUNT: vectors on random inputs. Keys and signatures are compared with the package cryptography,
if it and pycryptodome are installed, and H and G with hashlib. No outside implementation exposes the other functions, so they are
computed here from the mathematics that the text gives for them."""
import hashlib, random, sys
rng = random.Random(int(sys.argv[1]))
try:
    from Crypto.Hash import SHAKE256
    from cryptography.hazmat.primitives.asymmetric import mldsa
except ImportError:
    mldsa = None

q = 8380417
SETS = {44: (39, 128, 2**17, (q - 1) // 88, 4, 4, 2, 80), 65: (49, 192, 2**19, (q - 1) // 32, 6, 5, 4, 55),
        87: (60, 256, 2**19, (q - 1) // 32, 8, 7, 2, 75)}
x = lambda s: "x" + s.hex()
a = lambda *fs: x(b"".join(c.to_bytes(4, "little", signed=True) for f in fs for c in f))
b = lambda *fs: "b" + "".join(str(c) for f in fs for c in f)
poly = lambda lo=0, hi=q - 1: [rng.choice([rng.randint(lo, hi), rng.randint(lo, hi), lo, hi]) for _ in range(256)]
H, G = (lambda s, n, f=f: f(s).digest(n) for f in (hashlib.shake_256, hashlib.shake_128))
centred = lambda m, n: (m + (n - 1) // 2) % n - (n - 1) // 2
pack = lambda c, f: sum(v << c * i for i, v in enumerate(f)).to_bytes((c * len(f) + 7) // 8, "little")
unpack = lambda c, s: [int.from_bytes(s, "little") >> c * i & (1 << c) - 1 for i in range(8 * len(s) // c)]
packs = lambda lo, hi, fs: b"".join(pack((hi - lo).bit_length(), [hi - c for c in f]) for f in fs)
rev = [int(format(i, "08b")[::-1], 2) for i in range(256)].__getitem__
powers = [pow(1753, i, q) for i in range(512)]
ntt = lambda f: [sum(c * powers[(2 * rev(i) + 1) * j % 512] for j, c in enumerate(f) if c) % q for i in range(256)]
intt = lambda f: [sum(c * powers[-(2 * rev(i) + 1) * j % 512] for i, c in enumerate(f)) * pow(256, -1, q) % q for j in range(256)]
times = lambda f, g: [c * e % q for c, e in zip(f, g)]
apply = lambda A, v: [intt(add(*map(times, row, u))) for u in [list(map(ntt, v))] for row in A]
w1 = lambda g2, w: b"".join(pack(((q - 1) // (2 * g2) - 1).bit_length(), f) for f in w)
add = lambda *fs: [sum(c) % q for c in zip(*fs)]
sub = lambda f, g: [(c - e) % q for c, e in zip(f, g)]
each = lambda op, *vs: [[op(*c) for c in zip(*fs)] for fs in zip(*vs)]
norm = lambda v: max(abs(centred(c, q)) for f in v for c in f)
power2round = lambda r: ((r - centred(r, 2**13)) >> 13, centred(r, 2**13))

def product(f, g):
    """The product in R_q."""
    h = [0] * 512
    for i, c in enumerate(f):
        for j, e in enumerate(g if c else []):
            h[i + j] += c * e
    return [(h[i] - h[i + 256]) % q for i in range(256)]

def decompose(g2, r):
    """The nearest multiple of 2 g2, where q - 1 counts as 0."""
    r1 = (r + g2 - 1) // (2 * g2) % ((q - 1) // (2 * g2))
    return r1, centred(r - 2 * g2 * r1, q)

def use(g2, h, r):
    r1, r0 = decompose(g2, r)
    return (r1 + h * (1 if r0 > 0 else -1)) % ((q - 1) // (2 * g2))

def hintpack(omega, h):
    places = [[j for j in range(256) if f[j]] for f in h]
    return bytes(sum(places, [])).ljust(omega, b"\0") + bytes(sum(map(len, places[:i + 1])) for i in range(len(h)))

def hint(k, n):
    places = rng.sample(range(256 * k), n) if rng.randrange(2) else rng.sample(range(256, 512), n)
    return [[int(256 * i + j in places) for j in range(256)] for i in range(k)]

def ball(tau, s):
    stream, c = iter(H(s, 999)[8:]), [0] * 256
    for i in range(256 - tau, 256):
        j = next(j for j in stream if j <= i)
        c[i], c[j] = c[j], 1 - 2 * unpack(1, H(s, 8))[i + tau - 256]
    return c

uniform = lambda s: [c % 2**23 for c in unpack(24, G(s, 999)) if c % 2**23 < q][:256]
bounded = lambda eta, s: [eta - c % (2 * eta + 1) for c in unpack(4, H(s, 999)) if c < (15 if eta == 2 else 9)][:256]
mask = lambda g1, l, s, n: [[g1 - c for c in unpack(g1.bit_length(), H(s + ((n + r) % 2**16).to_bytes(2, "little"),
                             32 * g1.bit_length()))] for r in range(l)]

def general():
    s, t, m, n = rng.randbytes(34), rng.randbytes(rng.randrange(300)), rng.randrange(1, 300), rng.randrange(1, 9)
    i, r = rng.randrange(len(t) + 1), rng.choice([rng.randrange(q), 8192 * m + 4096 + n % 2, q - n])
    print(f"bitlen {m} => {m.bit_length()}\nmodPM {m - 150} {n} => {centred(m - 150, n)}")
    for w in (r, -r, q // 2 + n - 4):
        print(f"norm {w} => {abs(w)} {abs(centred(w, q))}")
    v = [[rng.randrange(-m, m) + q * rng.randrange(-1, 2) for _ in range(256)] for _ in range(n % 3)]
    print(f"norm {len(v)} {a(*v)} => {max([abs(c) for f in v for c in f] or [0])} {norm(v) if v else 0}")
    print(f"H {x(t)} {m} => {x(H(t, m))}\nH {b(unpack(1, t))} {m} => {x(H(t, m))}\nG {x(t)} {m} => {x(G(t, m))}")
    for name, f in ("H", H), ("G", G):
        out = f(t + s, m + n + 3)
        print(f"{name}.incremental {x(t[:i])} {x(t[i:])} {x(s)} {m} {n} 3 => {x(out[:m])} {x(out[m:-3])} {x(out[-3:])}")
    big, bits = int.from_bytes(s[:6], "little"), unpack(1, s)[:m % 40]
    print(f"IntegerToBits {big} {m} => {b(big >> j & 1 for j in range(m))}")
    print(f"IntegerToBytes {big} {n} => {x((big % 256**n).to_bytes(n, 'little'))}")
    print(f"BitsToInteger {b(bits)} => {int.from_bytes(pack(1, bits), 'little')}")
    print(f"BitsToBytes {b(bits)} => {x(pack(1, bits))}\nBytesToBits {x(s[:n])} => {b(unpack(1, s[:n]))}")
    for z in (big % 2**23, q - 1, q, 127 << 16, m):
        print(f"CoeffFromThreeBytes {x((z + n % 2 * 2**23).to_bytes(3, 'little'))} => {z if z < q else 'fail'}")
    f, g, c, e = poly(0, m), poly(-n, m), m.bit_length(), (n + m).bit_length()
    u, w = rng.randbytes(32 * c), rng.randbytes(32 * e)
    print(f"SimpleBitPack {a(f)} {m} => {x(pack(c, f))}\nBitPack {a(g)} {n} {m} => {x(packs(-n, m, [g]))}")
    print(f"SimpleBitUnpack {x(u)} {m} => {a(unpack(c, u))}\nBitUnpack {x(w)} {n} {m} => {a(m - j for j in unpack(e, w))}")
    print(f"Within {-n} {m} {a(g)} => 1\nWithin {1 - n} {m} {a(g)} => 0\nWithin {-n} {m - 1} {a(g)} => 0")
    print(f"RejNTTPoly {x(s)} => {a(uniform(s))}")
    print(f"Power2Round {r} =>", *power2round(r), f"\nBitRev8 {m % 256} => {rev(m % 256)}")
    f, g = poly(), poly()
    print(f"NTT {a(f)} => {a(ntt(f))}\nNTTinv {a(ntt(f))} => {a(f)}\nAddNTT {a(f)} {a(g)} => {a(add(f, g))}")
    print(f"MultiplyNTT {a(ntt(f))} {a(ntt(g))} => {a(ntt(product(f, g)))}")
    M, u, v = [[poly(), poly()] for _ in range(3)], [poly(), poly()], [poly(), poly()]
    print(f"AddVectorNTT 2 {a(*u)} {a(*v)} => {a(*map(add, u, v))}")
    print(f"ScalarVectorNTT 2 {a(f)} {a(*v)} => {a(*(times(f, e) for e in v))}")
    print(f"MatrixVectorNTT 3 2 {a(*sum(M, []))} {a(*v)} => {a(*(add(*map(times, row, v)) for row in M))}")
    for y in (rng.randint(-2**31 * q, 2**31 * q), -2**31 * q, 2**31 * q - 1, 2**31 * q, 2**31 * q + 1, -2**31 * q - 1):
        t = y * pow(q, -1, 2**32) % 2**32
        print(f"MontgomeryReduce {y} => {(y - t * q) >> 32 if abs(y) <= 2**31 * q else 'fail'}")
        t -= 2**32 * (t >= 2**31)
        print(f"MontgomeryReduce.signed {y} => {(y - t * q) >> 32 if -2**31 * q <= y < 2**31 * q else 'fail'}")

def parametrised(p, tau, lam, g1, g2, k, l, eta, omega):
    line = lambda *s: print(f"ML-DSA-{p}." + " ".join(map(str, s)))
    rho, K, tr, c = rng.randbytes(32), rng.randbytes(32), rng.randbytes(64), rng.randbytes(lam // 4)
    for v in range(16):
        line("CoeffFromHalfByte", v, "=>", eta - v % (2 * eta + 1) if v < (15 if eta == 2 else 9) else "fail")
    near = lambda: (rng.randrange(89) * g2 + rng.randrange(-2, 3)) % q
    for r in [near() for _ in range(30)] + [0, 1, q - 1, q - g2, q - 1 - g2, rng.randrange(q)]:
        z = rng.choice([rng.randint(-g2, g2), 0, 1, -1]) % q
        line("Decompose", r, "=>", *decompose(g2, r) * 2)
        line("MakeHint", z, r, "=>", int(decompose(g2, r)[0] != decompose(g2, (r + z) % q)[0]))
        line("UseHint 0", r, "=>", use(g2, 0, r))
        line("UseHint 1", r, "=>", use(g2, 1, r))
    for n in (0, 1, omega - 1, omega):
        h = hint(k, n)
        y = hintpack(omega, h)
        line("HintBitPack", b(*h), "=>", x(y))
        line("HintBitUnpack", x(y), "=>", b(*h))
        # Each change of one byte gives the encoding of another hint or is refused.
        for i in rng.sample(range(omega + k), 8) + [0, n - 1, n, omega - 1, omega, omega + k - 1]:
            bad = bytearray(y)
            bad[i] = rng.choice([bad[i] + 1, bad[i] - 1, bad[i - 1], omega + 1, rng.randrange(256)]) % 256
            cuts = [0, *bad[omega:]]
            g = [[int(j in bad[u:min(v, omega)]) for j in range(256)] for u, v in zip(cuts, cuts[1:])]
            line("HintBitUnpack", x(bad), "=>", b(*g) if hintpack(omega, g) == bad else "fail")
    line("HintBitPack", b(*hint(k, omega + 1)), "=> fail")
    m = (q - 1) // (2 * g2)
    vec = lambda n, lo, hi: [poly(lo, hi) for _ in range(n)]
    t1, t0, s1, s2 = vec(k, 0, 1023), vec(k, -4095, 4096), vec(l, -eta, eta), vec(k, -eta, eta)
    z, w = vec(l, 1 - g1, g1), vec(k, 0, m - 1)
    pk = rho + b"".join(pack(10, f) for f in t1)
    sk = rho + K + tr + packs(-eta, eta, s1 + s2) + packs(-4095, 4096, t0)
    sig = c + packs(1 - g1, g1, z) + y
    line("pkEncode", x(rho), a(*t1), "=>", x(pk))
    line("pkDecode", x(pk), "=>", x(rho), a(*t1))
    line("skEncode", x(rho), x(K), x(tr), a(*s1), a(*s2), a(*t0), "=>", x(sk))
    line("skDecode", x(sk), "=>", x(rho), x(K), x(tr), a(*s1), a(*s2), a(*t0))
    line("sigEncode", x(c), a(*z), b(*h), "=>", x(sig))
    line("sigDecode", x(sig), "=>", x(c), a(*z), b(*h))
    line("sigDecode", x(sig[:-1] + b"\xff"), "=>", x(c), a(*z), "fail")
    line("w1Encode", a(*w), "=>", x(w1(g2, w)))
    # Coefficients just outside the ranges that the encoders require
    for e in (-1, 1):
        out = lambda v: a(*each(lambda c: c + e, v))
        line("pkEncode", x(rho), out(t1), "=> fail")
        line("sigEncode", x(c), out(z), b(*h), "=> fail")
        line("w1Encode", out(w), "=> fail")
        for parts in (out(s1), a(*s2), a(*t0)), (a(*s1), out(s2), a(*t0)), (a(*s1), a(*s2), out(t0)):
            line("skEncode", x(rho), x(K), x(tr), *parts, "=> fail")
    line("sigEncode", x(c), a(*z), b(*hint(k, omega + 1)), "=> fail")
    line("SampleInBall", x(c), "=>", a(ball(tau, c)))
    line("RejBoundedPoly", x(tr + K[:2]), "=>", a(bounded(eta, tr + K[:2])))
    s = [bounded(eta, tr + bytes([r, 0])) for r in range(l + k)]
    line("ExpandS", x(tr), "=>", a(*s[:l]), a(*s[l:]))
    n = rng.choice([rng.randrange(300), 2**16 - 2])
    line("ExpandMask", x(tr), n, "=>", a(*mask(g1, l, tr, n)))
    z, r = vec(k, 0, q - 1), vec(k, 0, q - 1)
    high, low = (each(lambda c: decompose(g2, c)[i], r) for i in (0, 1))
    line("vec", a(*z), a(*r), b(*h), "=>", *(a(*each(lambda c: power2round(c)[i], r)) for i in (0, 1)), a(*high), a(*low),
         a(*high), a(*low), b(*each(lambda u, v: int(decompose(g2, v)[0] != decompose(g2, (u + v) % q)[0]), z, r)),
         a(*each(lambda u, v: use(g2, u, v), h, r)))

def attempt(p, tau, lam, g1, g2, k, l, eta, omega):
    """Passes of the signing loop with s1, s2 and t0 chosen so that each check is just met or just missed."""
    A, mu, rho, kappa = [[poly() for _ in range(l)] for _ in range(k)], rng.randbytes(64), rng.randbytes(64), rng.randrange(99)
    y, beta = mask(g1, l, rho, kappa), tau * eta
    w = apply(A, y)
    ct = H(mu + w1(g2, each(lambda c: decompose(g2, c)[0], w)), lam // 4)
    inverse = [pow(c, -1, q) for c in ntt(ball(tau, ct))]
    for miss in (None, "z", "r0", "ct0", "h"):
        sign, h = rng.choice([-1, 1]), hint(k, omega + (miss == "h"))
        z = [poly(beta + 1 - g1, g1 - beta - 1) for _ in range(l)]
        z[-1][-1] = sign * (g1 - beta - (miss != "z"))
        r0, ct0 = each(lambda c: c * sign * (g2 - beta - 1), h), each(lambda c: c * sign * (beta + 2), h)
        i, j = rng.sample([j for j in range(256) if not h[0][j]], 2)
        r0[0][i], r0[0][j], ct0[0][j] = sign * (g2 - beta - (miss != "r0")), -sign, sign * (g2 - (miss != "ct0"))
        r = each(lambda c: (c + 2 * g2 * rng.randrange(1, 16)) % q, r0)
        s1, s2, t0 = ([times(ntt(f), inverse) for f in v] for v in (map(sub, z, y), map(sub, w, r), ct0))
        print(f"ML-DSA-{p}.attempt {a(*s1)} {a(*s2)} {a(*t0)} {a(*sum(A, []))} {x(mu)} {x(rho)} {kappa} =>",
              "fail" if miss else f"{x(ct)} {a(*each(lambda c: c % q, z))} {b(*h)}")

def loop(p, tau, lam, g1, g2, k, l, eta, omega):
    """The signing loop with A, s1, s2 and t0 zero, where the first pass is rejected and the next two are accepted."""
    mu, zero = rng.randbytes(64), [0] * 256
    rho = next(s for s in iter(lambda: rng.randbytes(64), None)
               if [norm(mask(g1, l, s, n * l)) < g1 - tau * eta for n in range(3)] == [False, True, True])
    print(f"ML-DSA-{p}.while {a(*[zero] * l)} {a(*[zero] * k)} {a(*[zero] * k)} {a(*[zero] * k * l)} {x(mu)} {x(rho)} 0 =>",
          x(H(mu + w1(g2, [zero] * k), lam // 4)), a(*each(lambda c: c % q, mask(g1, l, rho, l))), b(*[zero] * k))

def verify(p, tau, lam, g1, g2, k, l, eta, omega):
    """Signatures under a key with t1 = 0, for which anyone can choose z and h."""
    rho, M, h = rng.randbytes(32), rng.randbytes(9), hint(k, omega)
    pk, A = rho + bytes(320 * k), [[uniform(rho + bytes([s, r])) for s in range(l)] for r in range(k)]
    mu, bound = H(H(pk, 64) + M, 64), g1 - tau * eta
    for edge in (bound - 1, bound, -bound):
        z = [poly(1 - bound, bound - 1) for _ in range(l)]
        z[-1][-1] = edge
        sig = H(mu + w1(g2, each(lambda u, v: use(g2, u, v), h, apply(A, z))), lam // 4) + packs(1 - g1, g1, z) + hintpack(omega, h)
        print(f"ML-DSA-{p}.Verify_mu {x(pk)} {x(mu)} {x(sig)} => {int(abs(edge) < bound)}")
        if edge == bound - 1:
            print(f"ML-DSA-{p}.Verify_internal {x(pk)} {x(M)} {x(sig)} => 1")
            for key, bad in ((pk, bytes([sig[0] ^ 1]) + sig[1:]), (pk, sig[:-1] + b"\xff"), (pk, sig[:-1]), (pk, sig + b"\0"),
                             (pk[:-1], sig), (pk + b"\0", sig)):
                print(f"ML-DSA-{p}.Verify_internal {x(key)} {x(M)} {x(bad)} => 0")

def outside(p):
    seed, M, ctx = rng.randbytes(32), rng.randbytes(rng.randrange(99)), rng.randbytes(255)
    key = getattr(mldsa, f"MLDSA{p}PrivateKey").from_seed_bytes(seed)
    pk = key.public_key().public_bytes_raw()
    print(f"ML-DSA-{p}.publicKey {x(seed)} => {x(pk)}\nML-DSA-{p}.Verify {x(pk)} {x(M)} {x(key.sign(M, ctx))} {x(ctx)} => 1")
    # A message that ends within a byte. Its last two bits go into the byte with which pycryptodome pads.
    xof = SHAKE256.new(H(pk, 64) + bytes([0, 255]) + ctx + M)
    xof._padding = 0x1F << 2 | 2
    print(f"ML-DSA-{p}.Verify {x(pk)} {b(unpack(1, M), [0, 1])} {x(key.sign_mu(xof.read(64)))} {x(ctx)} => 1")
    if p == 44:
        sign = lambda s: x(key.sign_mu(H(H(pk, 64) + s, 64)))
        for n, digest in (1, hashlib.sha256(M).digest()), (3, hashlib.sha512(M).digest()), (11, G(M, 32)), (12, H(M, 64)):
            rest = bytes.fromhex("06096086480165030402") + bytes([n]) + digest
            print(f"ML-DSA-44.Verify {x(pk)} {x(M)} {sign(bytes([1, 255]) + ctx + rest)} {x(ctx)} {n} => 1")
        # A context of 256 bytes, signed as if its length were reduced modulo 256
        print(f"ML-DSA-44.Verify {x(pk)} {x(M)} {sign(bytes([1, 0]) + ctx + b'.' + rest)} {x(ctx + b'.')} 12 => 0")
        print(f"ML-DSA-44.Verify {x(pk)} {x(M)} {sign(bytes([0, 0]) + ctx + b'.' + M)} {x(ctx + b'.')} => 0")

count = int(sys.argv[2])
for _ in range(count):
    general()
for _ in range(-(-count // 20)):
    for p, values in SETS.items():
        parametrised(p, *values)
        attempt(p, *values)
        loop(p, *values)
    verify(44, *SETS[44])
    rho = rng.randbytes(32)
    print(f"ML-DSA-65.ExpandA {x(rho)} => {a(*(uniform(rho + bytes([s, r])) for r in range(6) for s in range(5)))}")
    for p in SETS if mldsa else []:
        outside(p)
