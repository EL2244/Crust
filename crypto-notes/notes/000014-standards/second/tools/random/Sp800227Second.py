#!/usr/bin/env python3
"""Sp800227Second.py SEED COUNT: the figures on the small schemes of the runner, party by party, and the examples
and MAC algorithms by hashlib, cryptography and PyCryptodome. Strings are Python strings of the characters 0 and 1."""
import functools, hashlib, hmac, random, sys
from cryptography.hazmat.primitives.asymmetric import ec, mlkem
from Crypto.Cipher import AES
from Crypto.Hash import CMAC, KMAC128, KMAC256

rng = random.Random(int(sys.argv[1]))
bits = lambda b: "".join(f"{v:08b}" for v in b)
raw = lambda s: int("0" + s, 2).to_bytes(len(s) // 8)
show = lambda s: f"b{s}" if len(s) % 8 else "x" + raw(s).hex()
r = lambda n: bits(rng.randbytes(n))
xor = lambda a, b: "".join(str(int(v) ^ int(b[i:i + 1] or 0)) for i, v in enumerate(a))
inv = lambda a: a.translate({48: 49, 49: 48})
counted = lambda *x: "".join(f"{len(s) % 256:08b}{s}" for s in x)

def sha(s):
    """SHA-256 of a string of bits, by FIPS 180-4 if it has no whole bytes."""
    if len(s) % 8 == 0:
        return bits(hashlib.sha256(raw(s)).digest())
    root = lambda p, k: next(v for v in [round(p ** (1 / k) * 2 ** 32)] for v in (v, v - 1) if v ** k <= p << 32 * k) % 2 ** 32
    primes = [p for p in range(2, 312) if all(p % q for q in range(2, p))]
    K, H = [root(p, 3) for p in primes], [root(p, 2) for p in primes[:8]]
    rot = lambda v, *k: functools.reduce(int.__xor__, ((v >> i | v << 32 - i) % 2 ** 32 for i in k))
    s += "1" + "0" * ((447 - len(s)) % 512) + f"{len(s):064b}"
    for at in range(0, len(s), 512):
        W = [int(s[at + i:at + i + 32], 2) for i in range(0, 512, 32)]
        for t in range(16, 64):
            W.append((W[-16] + W[-7] + (rot(W[-15], 7, 18) ^ W[-15] >> 3) + (rot(W[-2], 17, 19) ^ W[-2] >> 10)) % 2 ** 32)
        v = H
        for t in range(64):
            a, b, c, d, e, f, g, h = v
            T = h + rot(e, 6, 11, 25) + (e & f ^ ~e & g) + K[t] + W[t]
            v = [(T + rot(a, 2, 13, 22) + (a & b ^ a & c ^ b & c)) % 2 ** 32, a, b, c, (d + T) % 2 ** 32, e, f, g]
        H = [(x + y) % 2 ** 32 for x, y in zip(H, v)]
    return "".join(f"{h:032b}" for h in H)

def mac(key, data):
    key = (sha(key) if len(key) > 512 else key).ljust(512, "0")
    return sha(xor(key, "01011100" * 64) + sha(xor(key, "00110110" * 64) + data))[:64]

class Refused(Exception):
    pass

class Coins:
    def __init__(self):
        self.used = ""
    def __call__(self, n):
        self.used += r(n // 8)
        return self.used[-n:]

def check(ok):
    if not ok:
        raise Refused
def encrypt(coins, K, m):
    s = coins(8)
    return s + xor(m, sha(K + s))
def decrypt(K, c):
    check(len(c) >= 8)
    return xor(c[8:], sha(K + c[:8]))
def keygen(coins):
    ek = coins(16)
    return ek, inv(ek)
def encaps(coins, ek, a="0"):
    K = coins(40)
    return K, a + encrypt(coins, ek, K)
def decaps(dk, c, a="0"):
    check(c[:1] == a)
    return decrypt(inv(dk), c[1:])
def opened(cert):
    check(cert[:8] == sha(cert[8:])[:8])
    return cert[8:]
def parse(mu, s):
    check(mu <= len(s))
    return s[:mu], s[mu:]
certify = lambda key: sha(key)[:8] + key
masks = lambda k: rng.choice([[""] * k, [rng.choice(["", "", "", "", "1", "0001", "0" * 12 + "1"]) for _ in range(k)]])

def attempt(f):
    try:
        out = f()
        return " ".join(map(show, out)) if isinstance(out, tuple) else show(out)
    except Refused:
        return "fail 1"

def emit(name, args, f):
    """f takes the coins and gives the results. The run is repeated with one coin too few."""
    coins = Coins()
    try:
        out = f(coins) + " 3"
    except Refused:
        out = "fail 1"
    head = " ".join([f"second.{name}", *(str(a) if isinstance(a, int) else show(a) for a in args)])
    print(head, f"b{coins.used}101 => {out}")
    if coins.used:
        print(head, f"b{coins.used[:-1]} => fail 0")

def exchange(derive=lambda K: K, a="0"):
    def f(coins):
        ek, dk = keygen(coins)
        K, c = encaps(coins, ek, a)
        return attempt(lambda: (ek, c, derive(K), derive(decaps(dk, c, a))))
    return f

def composite(combine):
    def f(coins):
        (ek1, dk1), (ek2, dk2) = keygen(coins), keygen(coins)
        (K1, c1), (K2, c2) = encaps(coins, ek1), encaps(coins, ek2, "1")
        K = combine(K1, K2, c1, c2, ek1, ek2)
        return attempt(lambda: (ek1 + ek2, c1 + c2, K, K))
    return f

def figures():
    m = masks(8)
    def figure4(coins):
        ek, dk = keygen(coins)
        KB, c = encaps(coins, xor(ek, m[0]))
        return attempt(lambda: decaps(dk, xor(c, m[1]))) + " " + show(KB)
    emit("establish", m[:2], figure4)
    derive, mu, IDA, XA, IDB, XB = rng.randrange(2), rng.choice([16, 40, 41]), r(2), r(3), r(2), r(3)
    KDF = sha if derive else str
    def figure5(coins):
        ek, dk = keygen(coins)
        ek_, IDA_, XA_ = map(xor, (ek, IDA, XA), m)
        KB0, c = encaps(coins, ek_)
        kc, KB1 = parse(mu, KDF(KB0))
        t = mac(kc, bits(b"KC_1_E") + IDB + IDA_ + c + ek_ + XB + XA_)
        c_, t_, IDB_, XB_ = map(xor, (c, t, IDB, XB), m[3:])
        def alice():
            kc, KA1 = parse(mu, KDF(decaps(dk, c_)))
            check(mac(kc, bits(b"KC_1_E") + IDB_ + IDA + c_ + ek + XB_ + XA) == t_)
            return KA1
        return attempt(alice) + " " + show(KB1)
    emit("confirmation", [derive, mu, IDA, XA, IDB, XB, *m[:7]], figure5)
    ek, vk, other = r(2), r(2), r(2)
    dk, sk = (inv(rng.choices([k, r(2)], [5, 1])[0]) for k in (ek, vk))
    cert = lambda k: xor(certify(k), rng.choices(["", "01"], [7, 1])[0])
    def figure6(coins):
        K, c = encaps(coins, ek)
        certificate = ek + IDA + coins(8)
        c_, cc = map(xor, (c, encrypt(coins, K, certificate)), m)
        check(sha(decrypt(decaps(dk, c_), cc)) == sha(certificate))
        return show(certificate)
    emit("possession", [ek, dk, IDA, *m[:2]], figure6)
    def figure7(coins):
        ek, dk = keygen(coins)
        K, c = encaps(coins, xor(ek, m[0]))
        c_, d_ = map(xor, (c, encrypt(coins, K, XA)), m[1:])
        return show(decrypt(decaps(dk, c_), d_))
    emit("send", [XA, *m[:3]], figure7)
    A, B = cert(ek), cert(other)
    def figure8(coins):
        KB, c = encaps(coins, opened(A))
        KA = decaps(dk, xor(c, m[0]))
        t = xor(mac(KA, xor(c, m[0])), m[1])
        return show(KA) + " " + attempt(lambda: check(mac(KB, c) == t) or KB)
    emit("unilateral", [dk, A, *m[:2]], figure8)
    V = cert(vk)
    def figure9(coins):
        ek, dk = keygen(coins)
        KB, c = encaps(coins, xor(ek, m[0]))
        s = coins(8)
        sigma = s + sha(sk + s + counted(xor(ek, m[0]), vk, c, V))
        V_, sigma_, c_ = map(xor, (V, sigma, c), m[1:])
        def alice():
            vk_ = opened(V_)
            check(sigma_[8:] == sha(inv(vk_) + sigma_[:8] + counted(ek, vk_, c_, V_)))
            return parse(128, sha(decaps(dk, c_)))
        return attempt(alice) + " " + attempt(lambda: parse(128, sha(KB)))
    emit("ephemeral", [vk, sk, V, *m[:4]], figure9)
    def figure10(coins):
        ekB = opened(A)
        ek, dkE = keygen(coins)
        KB, cB = encaps(coins, ekB)
        K, c = encaps(coins, xor(ek, m[0]))
        KB_ = decaps(dk, xor(cB, m[1]))
        return attempt(lambda: sha(counted(decaps(dkE, xor(c, m[2])), KB))) + " " + show(sha(counted(K, KB_)))
    emit("staticEphemeral", [dk, A, *m[:3]], figure10)
    def figure11(coins):
        ekB, ekA = opened(B), opened(A)
        ek, dkE = keygen(coins)
        KB, cB = encaps(coins, ekB)
        K, c = encaps(coins, xor(ek, m[0]))
        KA, cA = encaps(coins, ekA, "1")
        KB_ = sha(decaps(inv(other), xor(cB, m[1])))
        alice = lambda: sha(counted(decaps(dkE, xor(c, m[2])), decaps(dk, xor(cA, m[3]), "1"), sha(KB)))
        return attempt(alice) + " " + show(sha(counted(K, KA, KB_)))
    emit("bilateral", [dk, inv(other), A, B, *m[:4]], figure11)

def macs():
    names = "sha256 sha512_256 sha384 sha512 sha3_256 sha3_384 sha3_512".split()
    for row in range(15):
        data, n = rng.randbytes(rng.randrange(100)), 8 * rng.randrange(8, 17)
        key, more = rng.randbytes(rng.randrange(32, 65) if row < 9 else 16 + 8 * (row % 3)), ""
        if row < 7:
            out = hmac.digest(key, data, names[row])
        elif row < 9:
            L, S = rng.randrange(16, 40), rng.choice([b"", b"KC"])
            out, more = [KMAC128, KMAC256][row - 7].new(key=key, data=data, mac_len=L, custom=S).digest(), f" {8 * L} x{S.hex()}"
        elif row < 12:
            out = CMAC.new(key, data, ciphermod=AES).digest()
        else:
            iv = rng.randbytes(12)
            out, more = AES.new(key, AES.MODE_GCM, nonce=iv).update(data).digest(), f" x{iv.hex()}"
        tag = out[:n // 8]
        head = f"second.MacTag {row}{more} {n} x{key.hex()} x{data.hex()}"
        print(f"{head} x{tag.hex()} => x{tag.hex()}")
        print(f"{head} x{tag[:-1].hex()} => x{tag.hex()} fail 1")
        if row >= 9:
            print(f"second.MacTag {row}{more} {n} x{key.hex()}00 x{data.hex()} x => fail 1 fail 1")

def ecdh():
    n = 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
    def f(coins):
        A, B = (ec.derive_private_key(int(coins(320), 2) % (n - 1) + 1, ec.SECP256R1()) for _ in range(2))
        K = sha(f"{1:032b}" + bits(B.exchange(ec.ECDH(), A.public_key())) + info)
        return " ".join(f"{q.x} {q.y}" for q in (A.public_key().public_numbers(), B.public_key().public_numbers())) + f" {show(K)}" * 2
    info = r(5)
    emit("ECDH", [info], f)
    print(f"second.ECDH.foreign 1 1 {show(r(40))} => fail 1 0")
    print(f"second.ECDH.Encaps fail {show(r(40))} => fail 1")

def rsa():
    n, e, d, m = 2003 * 2011, 17, pow(17, -1, 2002 * 2010), masks(1)
    def f(coins):
        Z = next((z for z in [coins(24) for _ in range(3)] if 1 < int(z, 2) < n - 1), None)
        check(Z)
        c = int(xor(f"{pow(int(Z, 2), e, n):024b}", m[0]), 2)
        return attempt(lambda: check(1 < c < n - 1) or sha(f"{pow(c, d, n):024b}")) + " " + show(sha(Z))
    emit("RSASVE", [n, e, d, *m], f)

for case in range(int(sys.argv[2])):
    rsa()
    emit("random", [3], lambda coins: show(coins(24)))
    emit("DONOTUSE", [8, 16], lambda coins: coins(8) and f"{show(coins(16))} {show(coins.used[8:])}")
    emit("KEMFROMPKE", [], exchange())
    emit("retaining", [], exchange(a="1"))
    emit("derived", [], exchange(sha))
    emit("retained", [], lambda coins: attempt(lambda: (*keygen(coins), coins.used)))
    emit("composite", [], composite(lambda *x: sha(counted(*x, "101"))))
    emit("keysOnly", [], composite(lambda K1, K2, *_: sha(K1 + K2)))
    figures()
    K = r(4)
    s = [(a, rng.randrange(1, min(9, 33 - a))) for a in rng.sample(range(32), 3)]
    cover = [i for a, k in s for i in range(a, a + k)]
    print(f"second.segments {show(K)} 3", *(v for t in s for v in t), "=>", int(len(cover) == len(set(cover))),
          *(show(K[a:a + k]) for a, k in s))
    s = [rng.randrange(300) for _ in range(rng.randrange(2, 4))]
    print(f"second.strength {s[0]} {s[1]} {len(s) - 2}", *s[2:], "=>", min(s))
    second, provider, x = rng.randrange(2), rng.randrange(2), [r(rng.randrange(1, 4)) for _ in range(6)]
    data = bits(f"KC_{1 + second}_{'ED'[provider]}".encode()) + "".join(x[i ^ provider] for i in range(6))
    print(f"second.MAC_Data {second} {provider} 16", *map(show, x), "=>", show(data), show(data) if len(x[3]) >= 16 else "fail")
    mu = rng.randrange(40)
    print(f"second.parse {mu} {show(K)} =>", attempt(lambda: parse(mu, K)))
    info, S = r(4), [r(rng.randrange(40)) for _ in range(3)]
    print(f"second.combine {show(info)} 3", *map(show, S), "=>", show(sha(f"{1:032b}" + "".join(S) + info)))
    a = [rng.randrange(2) for _ in range(rng.randrange(1, 4))]
    print(f"second.approved {len(a)}", *a, "=>", int(len(a) > 1 and any(a)), int(all(a)))
    s, a, b = (rng.choice([128, 192, 256, 384]) for _ in range(3))
    print(f"second.nonce {s} {a} {b} => {int(min(a, b) >= s)} {int(a >= s and b >= 2 * s)}")
    a = [(rng.randrange(2), rng.randrange(3)) for _ in range(3)]
    good = all(i < j if t == u else t < u and j == 0 for (t, i), (u, j) in zip(a, a[1:]))
    print("second.Stamped 3", *(v for t in a for v in t), "=>", int(good))
macs()
ecdh()
for size, Key in (768, mlkem.MLKEM768PrivateKey), (1024, mlkem.MLKEM1024PrivateKey):
    seed = rng.randbytes(64)
    print(f"second.ML-KEM.KeyGen {size} x{seed[:63].hex()} => fail 0")
    print(f"second.ML-KEM.Encaps {size} x{Key.from_seed_bytes(seed).public_key().public_bytes_raw().hex()} x00 => fail 0")
