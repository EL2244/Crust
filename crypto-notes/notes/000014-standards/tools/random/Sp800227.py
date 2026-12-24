#!/usr/bin/env python3
"""Sp800227.py SEED COUNT: vectors on random inputs. The MAC algorithms are those of hmac, cryptography and pycryptodome,
and ECDH and ML-KEM are those of cryptography. The constructions are computed here from the prose of the text, over the small
components that lean/Run/Sp800227.lean describes."""
import hashlib, hmac, math, random, sys
from Crypto.Hash import KMAC128, KMAC256
from cryptography.hazmat.primitives import cmac
from cryptography.hazmat.primitives.asymmetric import ec, mlkem, rsa
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.ciphers.algorithms import AES
from cryptography.hazmat.primitives.kdf.concatkdf import ConcatKDFHash
from cryptography.hazmat.primitives.hashes import SHA256
rng = random.Random(int(sys.argv[1]))
x = lambda *s: " ".join(str(a) if type(a) in (int, str) else "x" + a.hex() for a in s)
bits = lambda s: "".join(f"{c:08b}" for c in s)
cut = lambda s, n: (int(bits(s)[:n], 2) << -n % 8).to_bytes(-(-n // 8))
sha = lambda *s: hashlib.sha256(b"".join(s)).digest()
xor = lambda a, b: bytes(i ^ j for i, j in zip(a, b))
some = lambda n=20: rng.randbytes(rng.randrange(2, n))
HASHES = {"SHA-1": "sha1", "SHA-224": "sha224", "SHA-512/224": "sha512_224", "SHA3-224": "sha3_224", "SHA-256": "sha256",
          "SHA-512/256": "sha512_256", "SHA-384": "sha384", "SHA-512": "sha512", "SHA3-256": "sha3_256",
          "SHA3-384": "sha3_384", "SHA3-512": "sha3_512"}

class Stop(Exception):
    """fail, or 0 for a computation that does not end."""

def draw(n, r):
    if r == b"\0" or len(r) != n:
        raise Stop("0" if r == b"\0" else "fail")
    return r

def check(ok):
    if not ok:
        raise Stop("fail")

def message(seed, k, c):
    """The m from which ML-KEM with k = 3 or 4 made the ciphertext c, by decryption."""
    q, (du, dv), numbers = 3329, {3: (10, 4), 4: (11, 5)}[k], lambda d, s: [int.from_bytes(s, "little") >> d * i & 2**d - 1 for i in range(256 * len(s) // (32 * d))]
    expand = lambda d, s: [(q * y + 2**(d - 1)) >> d for y in numbers(d, s)]
    sigma, u, w = hashlib.sha3_512(seed[:32] + bytes([k])).digest()[32:], expand(du, c[:32 * du * k]), expand(dv, c[32 * du * k:])
    for i in range(k):
        s = [(a & 1) + (a >> 1 & 1) - (a >> 2 & 1) - (a >> 3) for a in numbers(4, hashlib.shake_256(sigma + bytes([i])).digest(128))]
        for a, sa in enumerate(s):
            for b in range(256) if sa else ():
                w[(a + b) % 256] -= sa * u[256 * i + b] * (1 if a + b < 256 else -1)
    return sum(((4 * (v % q) + q) // (2 * q) % 2) << i for i, v in enumerate(w)).to_bytes(32, "little")

class Small:
    def __init__(self, p):
        self.p, self.number = p, p.to_bytes(2)
    coins = lambda self: rng.randbytes(32)
    keygen = lambda self, r: (sha(self.number, draw(32, r)), r)
    prepare = lambda self, ek: rng.randbytes(32)
    encaps = lambda self, ek, s: (sha(ek, draw(32, s)), xor(s, sha(ek)))
    def decaps(self, dk, c):
        K = sha(ek := sha(self.number, dk), xor(draw(32, c), sha(ek)))
        return sha(K) if self.p % 2 else K

class Lattice(Small):
    """The randomness of an encapsulation is found afterwards."""
    keys, made = {}, {}
    coins = lambda self: rng.randbytes(64)
    def keygen(self, r):
        key = getattr(mlkem, f"MLKEM{self.p}PrivateKey").from_seed_bytes(draw(64, r))
        ek = key.public_key().public_bytes_raw()
        self.keys[ek] = self.keys[r] = key, r
        return ek, r
    def prepare(self, ek):
        key, r = self.keys[ek]
        K, c = key.public_key().encapsulate()
        self.made[s := message(r, self.p // 256, c)] = K, c
        return s
    encaps = lambda self, ek, s: self.made[draw(32, s)]
    decaps = lambda self, dk, c: self.keys[dk][0].decapsulate(c)

enc = lambda K, m, s: draw(16, s) + bytes((a + sha(K, s)[0]) % 256 for a in m)
dec = lambda K, c: bytes((a - sha(K, draw(16, c[:16]))[0]) % 256 for a in c[16:])
kdf = lambda K: (lambda y: (y[:16], y[16:]))(ConcatKDFHash(SHA256(), 41, b"").derive(K))
tag = lambda key, *data: hmac.digest(key, b"".join(data), "sha256")[:9]
halves = lambda K: (sha(K)[:16], sha(K)[16:])
low = lambda *s: sha(*s)[0] % 2

def line(name, args, f):
    try:
        result = x(*f())
    except Stop as e:
        result = e.args[0]
    print(f"{name} {x(*args)} => {result}")

def spoil(*values):
    """The values, and lists of them in which one fails or does not end."""
    yield values
    for i in range(len(values)):
        yield values[:i] + (rng.choice([b"\0", b""]),) + values[i + 1:]

def constructions(U, V, W, whole):
    """With ML-KEM, whole is false and the operations that show a decapsulation key are left out."""
    p, r, s16, m = U.p, U.coins(), rng.randbytes(16), some()
    ek, dk = U.keygen(r)
    s, other = U.prepare(ek), rng.randbytes(32)
    K, c = U.encaps(ek, s)
    a, b, e, f = (some() for _ in range(4))
    changes = spoil if whole else lambda *values: [values]
    for r_, s_ in changes(r, s):
        pair = lambda: (U.keygen(r_), U.encaps(ek, s_), U.decaps(dk, c))[1:]
        line("correctness", (p, r_, s_), lambda: (pair()[0][0], pair()[1]))
        line("Figure4", (p, r_, s_), lambda: (pair()[1], pair()[0][0]))
        for bit in 0, 1:
            line("IND-CPA", (p, bit, r_, s_, other), lambda: (pair(), f"b{int(bit == low(ek, c, [K, other][bit]))}")[1:])
            for mask in bytes(len(c)), rng.randbytes(len(c)):
                line("IND-CCA", (p, bit, r_, s_, other, mask), lambda: (pair(), check(any(mask)),
                     f"b{int(bit == low(ek, c, [K, other][bit], U.decaps(dk, xor(c, mask))))}")[2:])
        for lax in 0, 1:
            line("Figure5", (p, lax, a, b, e, f, r_, s_), lambda: (check(pair()[1] == K or lax), kdf(pair()[1])[1], kdf(K)[1])[1:])
    t = tag(kdf(K)[0], b"KC_1_E", e, a, c, ek, f, b)
    line("Figure5.Bob", (p, e, f, ek, a, b, s), lambda: (c, t, kdf(K)[1]))
    for r_, s_, t_ in changes(r, s, s16):
        run = lambda: (U.keygen(r_), U.encaps(ek, s_), cm := enc(K, m, t_), dec(U.decaps(dk, c), cm))[2:]
        line("Figure7", (p, m, r_, s_, t_), lambda: run()[1:])
        if whole:
            line("KD-PKE", (p, r_, m, s_, t_), lambda: (ek, dk, c, *run()))
            line("KEMfromPKE", (p, r_, m, s_, t_), lambda: (ek, dk, c, run()[0], m, run()[1]))
    line("Figure6.Bob", (p, ek, a, s, s16), lambda: (c, enc(K, a + ek, s16), a + ek, sha(a, ek)))
    sk, cert = some(), b"\1" + ek
    vk, one = sha(sk), rng.randbytes(1) or b""
    one = bytes([one[0] | 1])
    sigma = lambda vk, named, cert: one + sha(vk, ek, U.number, named, c, cert)
    line("Figure9.Bob", (p, a, sk, b, ek, s, one), lambda: (sigma(vk, a, b), c, *halves(K)))
    for flag, key in (1, vk), (2, vk), (1, a):
        signed = bytes([flag]) + key
        line("Figure9", (p, vk, sk, signed, r, s, one), lambda: (check((flag, key) == (1, vk)), *halves(U.decaps(dk, c)), *halves(K))[1:])
    r2 = V.coins()
    ek2, dk2 = V.keygen(r2)
    s2 = V.prepare(ek2)
    K2, c2 = V.encaps(ek2, s2)
    combined = lambda K, K2: hashlib.sha3_256(K + K2 + c + c2 + ek + ek2 + U.number + V.number).digest()
    if not whole:
        return
    other_ek, other_dk = U.keygen(rB := U.coins())
    other_K, other_c = U.encaps(other_ek, s2)
    for r_, r2_, s_, s2_ in spoil(r, rB, s2, s):
        line("KeyAgreement", (p, r_, r2_, s_, s2_), lambda: (U.keygen(r_), U.encaps(ek, s2_), U.keygen(r2_), U.encaps(ek, s_),
             sha(U.decaps(dk, c), other_K), sha(K, U.decaps(other_dk, other_c)))[4:])
    line("keysOnly", (p, V.p, r, r2, s, s2), lambda: (sha(U.number, K, K2), sha(U.number, U.decaps(dk, c), V.decaps(dk2, c2))))
    for r_, r2_, s_, s2_ in spoil(r, r2, s, s2):
        line("Composite", (p, V.p, r_, r2_, s_, s2_), lambda: (U.keygen(r_), V.keygen(r2_), U.encaps(ek, s_), V.encaps(ek2, s2_),
             ek + ek2, dk + dk2, ek + ek2, c + c2, combined(K, K2), combined(U.decaps(dk, c), V.decaps(dk2, c2)))[4:])
    KA = U.decaps(dk, c)
    for t_ in tag(kdf(KA)[0], b"KC_1_E", e, a, c, ek, f, b), t[:-1], other[:9]:
        line("Figure5.Alice", (p, ek, dk, a, b, c, t_, e, f),
             lambda: (check(t_ == tag(kdf(KA)[0], b"KC_1_E", e, a, c, ek, f, b)), kdf(KA)[1])[1:])
    line("Figure6.Alice", (p, dk, c, s16 + m), lambda: [sha(dec(KA, s16 + m))])
    for dk_ in dk, other:
        line("Figure6", (p, ek, dk_, a, s, s16), lambda: (check(dec(U.decaps(dk_, c), enc(K, a + ek, s16)) == a + ek), a + ek)[1:])
        for lax in 0, 1:
            for flag in 1, 0:
                line("Figure8", (p, lax, dk_, bytes([flag]) + ek, s),
                     lambda: (check(flag and (lax or U.decaps(dk_, c) == K)), U.decaps(dk_, c), K)[1:])
    for flag, signature in (1, sigma(vk, vk, b"\1" + vk)), (0, sigma(vk, vk, b"\0" + vk)), (1, sigma(vk, a, b"\1" + vk)):
        line("Figure9.Alice", (p, ek, dk, bytes([flag]) + vk, signature, c),
             lambda: (check(flag and signature == sigma(vk, vk, b"\1" + vk)), *halves(KA))[1:])
    ekB, dkB = U.keygen(U.coins())
    sB = U.prepare(ekB)
    KB, cB = U.encaps(ekB, sB)
    for flag in 1, 0:
        line("Figure10", (p, dkB, bytes([flag]) + ekB, r, sB, s), lambda: (check(flag), sha(KA, KB), sha(K, U.decaps(dkB, cB)))[1:])
    y = [rng.randbytes(32) for _ in range(8)]
    line("Figure10.turns", (p, dkB, b"\1" + ekB, r, sB, y[0], y[1], s, y[2], y[3]),
         lambda: (ek, cB, dk, KB, *U.encaps(y[0], s)[::-1], U.decaps(dkB, y[1]), U.decaps(y[2], y[3])))
    ekB, dkB = W.keygen(W.coins())
    KB, cB = W.encaps(ekB, sB)
    (K_, c_), (KA_, cA_) = U.encaps(y[1], s), V.encaps(y[0], s2)
    line("Figure11.turns", (p, V.p, W.p, b"\1" + ek2, b"\1" + ekB, r, sB, dkB, *y[:3], s, s2, *y[3:7]),
         lambda: (ek2, ek, cB, dk, KB, c_, cA_, K_, KA_, W.decaps(dkB, y[2]), U.decaps(y[4], y[5]), V.decaps(y[3], y[6])))
    for fa, fb in (1, 1), (0, 1), (1, 0):
        line("Figure11", (p, V.p, W.p, dk2, bytes([fa]) + ek2, dkB, bytes([fb]) + ekB, r, sB, s, s2),
             lambda: (check(fa and fb), sha(KA, V.decaps(dk2, c2), KB), sha(K, K2, W.decaps(dkB, cB)))[1:])

def macs(turn):
    data, rows = some(200), []
    for name, h in [*HASHES.items()][4:]:
        key = rng.randbytes(rng.choice([16, 32, 64, 65]))
        rows.append(("HMAC-" + name, key, 0, b"", hmac.digest(key, data, h) if len(key) < 65 else None))
    for name, K in ("KMAC128", KMAC128), ("KMAC256", KMAC256):
        key, n, S = rng.randbytes(rng.choice([32, 64])), rng.randrange(8, 80), some(900)
        rows.append((name, key, 8 * n, S, K.new(key=key, data=data, mac_len=n, custom=S).digest()))
    for n in 16, 24, 32:
        key, iv = rng.randbytes(n), rng.randbytes(rng.randrange(8, 20))
        c = cmac.CMAC(AES(key))
        c.update(data)
        rows += [("CMAC", key, 0, b"", c.finalize()), ("GMAC", key, 0, iv, AESGCM(key).encrypt(iv, b"", data))]
    rows.append(("GMAC", key, 0, b"", None))
    for name, key, L, extra, out in rows:
        size = 8 * len(out or bytes(16))
        t = [63, 64, size, size + 1, rng.randrange(64, size + 1)][turn % 5]
        ok = out and 64 <= t <= size
        print(f"MacTag-{name} {x(key, data, L, extra, t)} =>", x(cut(out, t)) if ok else "fail")
        if ok:
            T = bits(out)[:t]
            for given in T, T[:-1], T[:-1] + "10"[int(T[-1])], T + "0":
                print(f"Ver-{name} {x(key, data, L, extra, t)} b{given} => b{int(given == T)}")

def ecdh(turn):
    """Row i of Table 24 of SP 800-56A, with each method of generating key pairs."""
    i, curve = turn % 3 + 1, [ec.SECP256R1(), ec.SECP384R1(), ec.SECP521R1()][turn % 3]
    n, size = curve.group_order, curve.key_size
    octets = lambda v: v.to_bytes(80)
    def pair(extra):
        c = rng.getrandbits(size + 64) if extra else rng.randrange(n - 1)
        return [octets(c)] if extra else [octets(n - 1), octets(c)], ec.derive_private_key(c % (n - 1) + 1, curve)
    (r, static), (s, ephemeral), (_, other) = pair(turn & 1), pair(turn & 2), pair(1)
    point = lambda k: (k.public_key().public_numbers().x, k.public_key().public_numbers().y)
    info = some()
    key = lambda k: ConcatKDFHash(SHA256(), 25, info + b"".join(v.to_bytes(66) for v in point(k))).derive(static.exchange(ec.ECDH(), k.public_key()))
    head = *point(static), static.private_numbers().private_value, key(ephemeral), *point(ephemeral)
    args = lambda k, *rest: x(i, 2, 200, 66, k, *rest[:4], info, *rest[4:])
    print(f"ECDH-KEM {args(len(r), 0, 0, 0, 0, *r, *s)} => {x(*head, key(ephemeral))}")
    print(f"ECDH-KEM {args(len(r), 0, 0, *point(other), *r, *s)} => {x(*head, key(other))}")
    for failing in (len(r), 0, 0, 1, 1, *r, *s), (len(r), 1, 1, 0, 0, *r, *s), (0, 0, 0, 0, 0, *s), (len(r), 0, 0, 0, 0, *r):
        print(f"ECDH-KEM {args(*failing)} => fail")

def rsasve(turn):
    """Row i of Table 2 of SP 800-56B, with primes from the package and Python's powers."""
    i, (a, b) = turn % 2, (some(), some())
    size, s, e = [256, 384][i], [112, 128][i], 65537
    numbers = rsa.generate_private_key(e, 8 * size).private_numbers()
    p, q = numbers.p, numbers.q
    key = lambda z, c: ConcatKDFHash(SHA256(), 25, a + c.to_bytes(size) + b).derive(z.to_bytes(size))
    n, d = p * q, pow(e, -1, math.lcm(p - 1, q - 1))
    z, other = (rng.randrange(2, n - 1) for _ in "ab")
    draws, c = ((n - 1).to_bytes(size), z.to_bytes(size)), pow(z, e, n)
    head = n, e, *[(n, d), (p, q, d), (d % (p - 1), d % (q - 1), pow(q, -1, p))][turn], key(z, c), c.to_bytes(size)
    args = lambda e, s, *rest: x(i, turn, 2, 200, e, s, p, q, a, b, *rest)
    print(f"RSASVE-KEM {args(e, s, b'', *draws)} => {x(*head, key(z, c))}")
    print(f"RSASVE-KEM {args(e, s, other.to_bytes(size), *draws)} => {x(*head, key(pow(other, d, n), other))}")
    for failing in (e, s + 1, b"", *draws), (3, s, b"", *draws), (e, s, b"", draws[0]), (e, s, b"1", *draws):
        print(f"RSASVE-KEM {args(*failing)} => fail")

for turn in range(count := int(sys.argv[2])):
    constructions(*(Small(2 * rng.randrange(1, 200) + (turn >> i & 1)) for i in range(3)), True)
    turn % 10 or constructions(Lattice([768, 1024][turn // 10 % 2]), Small(2), Small(2), False)
    macs(turn)
    turn > 3 or ecdh(turn)
    turn > 2 or rsasve(turn)
    S = [some() for _ in range(7)]
    print(f"DoNotUse {x(*S[:2])} => {x(S[0], S[0], S[1], S[1], S[1])}\nstr {x(S[0])} => b{bits(S[0])}")
    print(f"MAC_Data {turn % 4} {x(*S[:6])} => {x([b'KC_1_E', b'KC_2_E', b'KC_1_D', b'KC_2_D'][turn % 4] + b''.join(S[:6]))}")
    print(f"MAC_Data2 {x(*S[:6])} => {x(b'KC_2_D' + S[2] + S[4] + S[0] + S[1] + S[3] + S[5])}")
    print(f"Eph_D 128 {x(S[0])} => {x(S[0])}")
    for s in 8 * len(S[1]), 8 * len(S[1]) + 1:
        print(f"Eph_D {s} {x(*S[:2])} =>", "fail" if s % 8 else x(S[1]))
    for t in turn % 2, turn % 5 + 2:
        print(f"combine {8 * (turn + 20)} {x(*S[:t])} =>",
              x(ConcatKDFHash(SHA256(), turn + 20, b"").derive(b"".join(S[:t]))) if t > 1 else "fail")
    name, h = [*HASHES.items()][turn % 11]
    print(f"KeyCombine-{name} 512 {x(*S)} => {x(hashlib.new(h, b''.join(S)).digest())}")
    a, b, c = (rng.randrange(100, 300) for _ in "abc")
    print(f"strength {a} {b} => {min(a, b)}\nstrength {a} {b} {c} => {min(a, b, c)}")
    K, i = bits(S[0]), rng.randrange(16)
    print(f"split b{K} {i} => b{K[:i]} b{K[i:]}")
    for n in i, len(K), len(K) + 1:
        print(f"truncate b{K} {n} =>", f"b{K[:n]}" if n <= len(K) else "fail")
        print(f"parse b{K * 2} {i} {len(K) - i} {n} =>", f"b{K[:i]} b{K[i:]} b{K[:n]}" if n <= len(K) else "fail")
