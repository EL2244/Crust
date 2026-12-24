#!/usr/bin/env python3
"""Fips186Second.py SEED COUNT: the processes followed step by step on small parameters, where their limits are reached,
and values from PyCryptodome. The inputs come from Python's Mersenne Twister."""
import contextlib, hashlib, hmac, math, random, sys
from fractions import Fraction
from Crypto.Hash import SHA256, SHA512, SHAKE256
from Crypto.Math.Numbers import Integer
from Crypto.Math.Primality import lucas_test
from Crypto.PublicKey import ECC, RSA
from Crypto.Signature import DSS, eddsa, pss
from Crypto.Util.number import getPrime, isPrime
rng, count = random.Random(int(sys.argv[1])), int(sys.argv[2])
R, bits, x = rng.randrange, lambda v, n: "b" + (f"{v:0{n}b}" if n else ""), lambda s: "x" + s.hex()
up = lambda a, b: -(-a // b)
show = lambda r: "fail" if r is None else " ".join(map(str, r))
prime = lambda n: getPrime(n, rng.randbytes)

class Seeds:
    """Hash(seed) for seeds of n bits, as in Run/Fips186Second.lean."""
    def __init__(self, kind, hashlen, n):
        self.kind, self.hashlen, self.n = kind, hashlen, n
    def __call__(self, s):
        digest = hashlib.sha256(bytes(map(int, bits(s % 2**self.n, self.n)[1:]))).digest()
        return {100: int.from_bytes(digest) >> 256 - self.hashlen, 101: 0, 102: 2**self.hashlen - 1}[self.kind]
    def wide(self, s, length):
        return sum(self(s + i) << i * self.hashlen for i in range(up(length, self.hashlen))), s + up(length, self.hashlen)
    def text(self, s):
        return f"{self.kind} {self.hashlen} {bits(s, self.n)}"

def shawe_taylor(H, length, seed):
    if length < 2:
        return None
    if length < 33:
        counter = 0
        while True:
            c = 2**(length - 1) + (H(seed) ^ H(seed + 1)) % 2**(length - 1)
            c, counter, seed = c // 2 * 2 + 1, counter + 1, seed + 2
            if isPrime(c):
                return c, seed, counter
            if counter > 4 * length:
                return None
    if not (r := shawe_taylor(H, up(length, 2) + 1, seed)):
        return None
    c0, seed, counter = r
    old, (v, seed) = counter, H.wide(seed, length)
    t = up(2**(length - 1) + v % 2**(length - 1), 2 * c0)
    while True:
        if 2 * t * c0 + 1 > 2**length:
            t = up(2**(length - 1), 2 * c0)
        c, counter, (a, seed) = 2 * t * c0 + 1, counter + 1, H.wide(seed, length)
        z = pow(2 + a % (c - 3), 2 * t, c)
        if math.gcd(z - 1, c) == 1 and pow(z, c0, c) == 1:
            return c, seed, counter
        if counter >= 4 * length + old:
            return None
        t += 1

def construction(H, L, N1, N2, seed, e):
    found = []
    for N in N1, N2, up(L, 2) + 1:
        if not (r := (1, seed) if N == 1 else shawe_taylor(H, N, seed)):
            return None
        found, seed = found + [r[0]], r[1]
    p1, p2, p0 = found
    if math.gcd(p0 * p1, p2) != 1:
        return None
    low, counter, (v, seed) = math.isqrt(2**(2 * L - 1)), 0, H.wide(seed, L)
    y = pow(p0 * p1, -1, p2) or p2
    t = up(2 * y * p0 * p1 + low + v % (2**L - low), 2 * p0 * p1 * p2)
    while True:
        if 2 * (t * p2 - y) * p0 * p1 + 1 > 2**L:
            t = up(2 * y * p0 * p1 + low, 2 * p0 * p1 * p2)
        p, counter = 2 * (t * p2 - y) * p0 * p1 + 1, counter + 1
        if math.gcd(p - 1, e) == 1:
            a, seed = H.wide(seed, L)
            z = pow(2 + a % (p - 3), 2 * (t * p2 - y) * p1, p)
            if math.gcd(z - 1, p) == 1 and pow(z, p0, p) == 1:
                return p, p1, p2, seed
        if counter >= 5 * L:
            return None
        t += 1

toy = lambda m: lambda i, w: (w // 8 + i) % m == 0 if m else isPrime(w)
nth = lambda l, i: l[min(i, len(l) - 1)]
counted = lambda l: f"{len(l)} " + " ".join(map(str, l))

def factor(r1, r2, L, e, c, X, test):
    if math.gcd(2 * r1, r2) != 1:
        return None
    Rr = pow(r2, -1, 2 * r1) * r2 - pow(2 * r1, -1, r2) * 2 * r1
    for j in range(10**6):
        Y, i = nth(X, j) + (Rr - nth(X, j)) % (2 * r1 * r2), 0
        if c:
            Y, = [v for v in range(Y, Y + 8 * r1 * r2, 2 * r1 * r2) if v % 8 == c]
        while Y < 2**L:
            if math.gcd(Y - 1, e) == 1 and test(j + i, Y):
                return Y, nth(X, j)
            i += 1
            if i >= 20 * L:
                return None
            Y += (8 if c else 2) * r1 * r2

def miller_rabin(w, iterations, draws):
    a = ((w - 1) & (1 - w)).bit_length() - 1
    m, plain, more = (w - 1) >> a, None, None
    for b in [b for b in draws if 1 < b < w - 1][:iterations]:
        if math.gcd(b, w) > 1:
            more = more or math.gcd(b, w)
        z = pow(b, m, w)
        if z in (1, w - 1):
            continue
        for _ in range(a - 1):
            last, z = z, z * z % w
            if z in (1, w - 1):
                break
        else:
            last, z = z, z * z % w
            last, z = last if z == 1 else z, 1
        if z == 1:
            g = math.gcd(last - 1, w)
            return f"0 {more or (g if g > 1 else 'fail')}"
    return "1"

def window(L):
    return R(math.isqrt(2**(2 * L - 1)) + 1, 2**L)

def candidate(L, a, v, top):
    v = v if top > 3 else top << L - 2 | v % 2**(L - 2)
    return v + (a - v) % 8 if a else v | 1

def first(e, limit, c, admitted, test):
    i = 0
    for j in range(10**6):
        if admitted(w := nth(c, j)):
            if math.gcd(w - 1, e) == 1 and test(j, w):
                return w
            if (i := i + 1) >= limit:
                return None

def reduction(v, l, n, eps):
    rho = Fraction(2**l % (n - 1), n - 1)
    return None if 2**l < n or 2 * rho * (1 - rho) * (n - 1) > eps * 2**l or eps > Fraction(1, 2**64) else [v % (n - 1) + 1]

def secret(d, digest, dlen, n):
    k, size, mac = 0, n.bit_length(), lambda K, V: hmac.digest(K, V, "sha256")
    C = digest >> max(dlen - size, 0)
    seed = d.to_bytes(up(size, 8)) + (C % n if C > n else C).to_bytes(up(size, 8))
    K, V = bytes(32), b"\1" * 32
    for tag in b"\0", b"\1":
        K = mac(K, V + tag + seed); V = mac(K, V)
    while True:
        T = b""
        while 8 * len(T) < size:
            V = mac(K, V); T += V
        if 0 < (k := int.from_bytes(T) >> 8 * len(T) - size) < n:
            return k
        K = mac(K, V + b"\0"); V = mac(K, V)

# The curve y^2 = x^3 + 2x + 2 over GF(17) has 19 points, and G = (5, 1).
def add(P, Q, p=17):
    if P is None or Q is None:
        return P or Q
    if P[0] == Q[0] and (P[1] + Q[1]) % p == 0:
        return None
    l = (3 * P[0]**2 + 2) * pow(2 * P[1], -1, p) if P == Q else (Q[1] - P[1]) * pow(Q[0] - P[0], -1, p)
    return (u := (l * l - P[0] - Q[0]) % p), (l * (P[0] - u) - P[1]) % p
mul = lambda k, P: add(P, mul(k - 1, P)) if k else None
small = "17 2 2 5 1 19 1"
def signed(d, e, k):
    r = mul(k, (5, 1))[0] % 19
    s = pow(k, -1, 19) * (e + r * d) % 19
    return (r, s) if r and s else None

for _ in range(count):
    n = R(1, 70); a = R(2**n) if R(2) else 2**n - R(2); m = R(1, 2**R(1, 70))
    print(f"len {a} => {a.bit_length()} {max(a - 1, 0).bit_length()} {up(a.bit_length(), 8)}")
    print(f"power {a} {n} {m} => {pow(a, n, m)}")
    z = R(-3, m + 3)
    print(f"inverse {z} {m} => {pow(z, -1, m) if 0 < z < m and math.gcd(z, m) == 1 else 'fail'}")
    print(f"integer {bits(a, n + 3)} => {a}\nbitString {n + 1} {a} => {bits(a, n + 1)}")
    print(f"octetString 9 {a} => {x(a.to_bytes(9))} {x(a.to_bytes(9, 'little'))}")
    N = R(1, 2**12); v = rng.choice([N, N + 1, R(2**N.bit_length())]) % 2**N.bit_length(); extra = R(5)
    print(f"reducedOctets {bits(v << extra, N.bit_length() + extra)} {N} => {x((v % N if v > N else v).to_bytes(up(N.bit_length(), 8)))}")
    print(f"reducedOctets b1 {N + 1} => {x((1).to_bytes(up((N + 1).bit_length(), 8)))}")
    w = rng.choice([R(5, 400) | 1, 561, 2047, 1105, 3**R(2, 7), prime(20) * prime(20), prime(R(4, 90))])
    draws, k = [R(2**w.bit_length()) for _ in range(6)] + [2], R(5)
    print(f"millerRabin {w} {k} {' '.join(map(str, draws))} => {miller_rabin(w, k, draws + [2] * k)}")
    c = (a + 1)**2 + R(-1, 2)
    print(f"perfectSquare {c} => {int(math.isqrt(c)**2 == c)}")
    print(f"jacobi {z} {m | 1} => {Integer.jacobi_symbol(z % (m | 1), m | 1)}")
    w = rng.choice([R(100, 20000) | 1, 323, 377, 1159, 1829, 3827, 5459, 5777, prime(R(8, 200)), prime(30)**2])
    print(f"lucas {w} => {lucas_test(w)}")
    c = R(2, 2**R(2, 30)) if R(2) else prime(12) * prime(12)
    print(f"trialDivision {c} => {int(isPrime(c))}")
    L, Y, J, h = R(2, 40), R(2**30), R(40), rng.choice([1, prime(40)])
    base = [p for p in range(2, L + 1) if isPrime(p)]
    marks = [0] * (J + 1)
    for p in base:
        marks[-Y * pow(h, -1, p) % p::p] = [1] * len(marks[-Y * pow(h, -1, p) % p::p])
    print(f"factorBase {L} => {show(base)}\nsieve {L} {Y} {J} {h} => b{''.join(map(str, marks))}")
    H = Seeds(rng.choice([100] * 4 + [101, 102]), rng.choice([1, 7, 33, 64, 256]), R(1, 50)); s = R(2**H.n)
    print(f"advance {bits(s, H.n)} {a} => {bits((s + a) % 2**H.n, H.n)}")
    length = rng.choice([R(6), R(28, 40), R(33, 140)])
    r = shawe_taylor(H, length, s)
    print(f"randomPrime {H.text(s)} {length} => {show(r and (r[0], bits(r[1] % 2**H.n, H.n), r[2]))}")
    L = R(20, 130); room = L - up(L, 2) - 4; N1 = rng.choice([1, R(1, room)]); N2 = rng.choice([1, room - N1, R(1, room - N1 + 1)])
    e = rng.choice([3, 15, 65537, 105])
    r = construction(H, L, N1, N2, s, e)
    print(f"construction {H.text(s)} {L} {N1} {N2} {e} => {show(r and (*r[:3], bits(r[3] % 2**H.n, H.n)))}")
    L = R(36, 60); r1, r2, c, t = prime(R(3, 9)), prime(R(3, 9)), rng.choice([0, 1, 3, 5, 7]), rng.choice([0, 50, 20 * L, 2**40])
    X = [2**L - R(1, 2**14), 2**L - R(1, 2**18), window(L - 1) + 2**(L - 2) + 2**(L - 3)]
    print(f"probablePrimeFactor {r1} {r2} {L} {e} {c} {t} {counted(X)} => {show(factor(r1, r2, L, e, c, X, toy(t)))}")
    L, s = R(1000, 2200), R(480, 520) + rng.choice([0, 250, 500, 510, 1020, 1520]); lg = math.log2(L)
    sizes = [s <= L - lg - 7, s <= L - lg - 10, s <= L - up(L, 2) - 4, s <= L / 2 - lg - 7, s < L - lg - 6, s < L / 2 - lg - 7]
    print(f"sizes {L} {s} => b{''.join(str(int(b)) for b in sizes)}")
    v, top, L = R(2**12), R(5), 12
    print(f"candidate {L} {c} {v} {top} => {candidate(L, c, v, top)}")
    cs, limit, t = [R(100) | 1 for _ in range(30)] + [99], R(1, 12), R(5, 20)
    print(f"firstPrime 3 {limit} 50 {t} {show(cs)} => {first(3, limit, cs, lambda w: w >= 50, toy(t)) or 'fail'}")
    n = rng.choice([R(2, 40), R(2, 2**80), 2**R(70, 80) - R(9)]); l = n.bit_length() + rng.choice([-1, 0, 1, 62, 63, 64]); v = R(2**l)
    eps = rng.choice([Fraction(0), Fraction(1, 2**64), Fraction(1, 2**63), Fraction(1, 2**70), Fraction(-1, 2**64)])
    print(f"byReduction {bits(v, l)} {n} {eps.numerator} {eps.denominator} => {show(reduction(v, l, n, eps))}")
    n, l = R(20), R(6); v = R(2**l)
    print(f"byDiscarding {bits(v, l)} {n} => {v + 1 if 1 < n < 2**l and v <= n - 2 else 'fail'}")
    size, t = R(222, 227), R(62, 67); n = R(2**(size - 1), 2**size); v = R(2**(size + t)); u = rng.choice([n - 2, n - 1, R(2**size)])
    print(f"secretByReduction {n} {t} {bits(v, size + t)} => {v % (n - 1) + 1 if size >= 224 and t >= 64 else 'fail'}")
    print(f"secretByRejection {n} {bits(u, size)} => {'fail' if size < 224 else u + 1 if u <= n - 2 else 'fail fail'}")
    n = rng.choice([R(2, 40), 2**R(250, 600) + R(9), R(2, 2**300)]); d, dlen = R(1, n), rng.choice([256, n.bit_length()])
    v = n if dlen != 256 else R(2**256)
    print(f"secret 2 {n} {d} {bits(v, dlen)} => {secret(d, v, dlen, n)}")
    d, dlen, ks = R(1, 19), R(9), [R(1, 19) for _ in range(3)] + [None]; v = R(2**dlen); e = v >> max(dlen - 5, 0)
    r = next((s for k in ks[:3] if (s := signed(d, e, k))), None)
    print(f"ecdsa-sign-digest {small} {bits(v, dlen)} {d} {counted([k or 'fail' for k in ks])} => {show(r)}")
    for r in range(-1, 21):
        s = R(-1, 21); Q = mul(R(19), (5, 1))
        P = 0 < r < 19 and 0 < s < 19 and add(mul(e * pow(s, -1, 19) % 19, (5, 1)), mul(r * pow(s, -1, 19) % 19, Q))
        print(f"ecdsa-verify-digest {small} {bits(v, dlen)} {r} {s} {show(Q)} => {int(bool(P) and P[0] % 19 == r)}")
    M = rng.randbytes(R(40)); v = int.from_bytes(hashlib.sha256(M).digest())
    print(f"ecdsa-deterministic-small {small} 2 {x(M)} {d} => {show(signed(d, v >> 251, secret(d, v, 256, 19)))}")

# Key pairs of 2048 bits, with a test that is no test of primality, so that the outer loops are reached.
L, e, far = 1024, 65537, lambda a, b: abs(a - b) > 2**924
for _ in range(up(count, 10)):
    a, b, t = rng.choice([0, 1, 3, 5, 7]), rng.choice([0, 1, 3, 5, 7]), R(1, 4)
    dp = [(R(2**L), R(5)) for _ in range(3)] + [(window(L), 4)]
    p = first(e, 10 * L, [candidate(L, a, *d) for d in dp], lambda w: 2 * w * w >= 4**L, toy(t))
    dq = [(p - R(2**924), 4) for _ in range(4)] + [(R(2**L), R(5)) for _ in range(3)] + [(window(L), 4)]
    q = first(e, 20 * L, [candidate(L, b, *d) for d in dq], lambda w: 2 * w * w >= 4**L and far(p, w), toy(t))
    flat = lambda ds: f"{len(ds)} " + " ".join(f"{v} {top}" for v, top in ds)
    print(f"probable {L} {e} {a} {b} {t} {flat(dp)} {flat(dq)} => {p} {q}")
    lengths, t = [R(141, 300) for _ in range(4)], 1
    Xp = [window(L)]; Xq = [[Xp[0] - R(2**924)], [Xp[0] + 2**924], [window(L)]]
    chances = f"{counted(Xp)} 3 " + " ".join(map(counted, Xq))
    def finish(first_pair, pairs):
        p, X = factor(*first_pair, L, e, a, Xp, toy(t))
        return next((p, q) for k, r in enumerate(pairs) for q, Y in [factor(*r, L, e, b, nth(Xq, k), toy(t))] if far(p, q) and far(X, Y))
    H = Seeds(100, 256, 230)
    def two(N1, N2):
        global seed
        r1, seed, _ = shawe_taylor(H, N1, seed); r2, seed, _ = shawe_taylor(H, N2, seed)
        return r1, r2
    for s in iter(lambda: R(2**230), None):
        seed = s
        with contextlib.suppress(TypeError):  # B.6 fails on a few seeds
            r = finish(two(*lengths[:2]), (two(*lengths[2:]) for _ in range(9)))
            break
    print(f"probableWithProvable {H.text(s)} {L} {e} 112 {a} {b} {show(lengths)} {t} {chances} => {show(r)}")
    starts = [prime(lengths[0]), prime(lengths[1])] + [prime(lengths[2 + i % 2]) for i in range(6)]
    r = finish(starts[:2], zip(starts[2::2], starts[3::2]))
    print(f"probableWithProbable {L} {e} {a} {b} {show(lengths)} {t} {show(starts[:2])} 3 {show(starts[2:])} {chances} => {show(r)}")
    key = RSA.generate(2048, rng.randbytes); M = rng.randbytes(R(50)); salt = rng.randbytes(R(33))
    S = pss.new(key, salt_bytes=len(salt), rand_func=lambda _: salt).sign(SHA256.new(M))
    print(f"pss-sign 2 0 {x(M)} {x(salt)} {key.n} {key.d} => {x(S)}\npss-verify-any 2 0 {x(M)} {x(S)} {key.n} {key.e} => 1")
    S = pss.new(key, salt_bytes=33, rand_func=rng.randbytes).sign(SHA256.new(M))
    print(f"pss-verify-any 2 0 {x(M)} {x(S)} {key.n} {key.e} => 0")
    print(f"privateExponent 1024 {key.e} {key.p} {key.q} => {key.d}\ncriteria 1024 {key.e} {key.p} {key.q} {key.d} => 1")
    for name, size, H in ("Ed25519", 32, SHA512), ("Ed448", 57, SHAKE256):
        d, c = rng.randbytes(size), rng.randbytes(R(5)); key = eddsa.import_private_key(d); Q = key.public_key().export_key(format="raw")
        print(f"{name}-key x {x(d)} => {x(d)} {x(Q)}")
        print(f"{name}ph-sign {x(c)} {x(d)} {x(Q)} {x(M)} => {x(eddsa.new(key, 'rfc8032', c).sign(H.new(M)))}")
        print(f"{name}-sign x {x(d)} {x(Q)} {x(M)} => {x(eddsa.new(key, 'rfc8032').sign(M))}")
    key = ECC.generate(curve="P-384", randfunc=rng.randbytes); S = DSS.new(key, "deterministic-rfc6979").sign(SHA512.new(M))
    print(f"ecdsa-deterministic 3 4 {x(M)} {key.d} => {int.from_bytes(S[:48])} {int.from_bytes(S[48:])}")
