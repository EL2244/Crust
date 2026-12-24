#!/usr/bin/env python3
"""Sp800135Second.py SEED COUNT: vectors on random inputs. The program openssl gives TLS, SSH, X9.63 and X9.42. The
rest, and all cases with the small hash function, whose limits are in reach, are the formulas over hmac and AES."""
import hashlib, hmac, os, random, subprocess, sys
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "convert"))
from Sp800135Second import md5_pairs, p_md5
rng = random.Random(int(sys.argv[1]))  # Python's Mersenne Twister
x = lambda *a: " ".join("x" + s.hex() for s in a)
s = lambda *a: " ".join(f"x{b.hex()} {len(b)}" for b in a)
out = lambda *words: print("second." + " ".join(map(str, words)))
some = lambda a, b: rng.randbytes(rng.randrange(a, b + 1))

def kdf(name, n, **options):
    args = [w for k, v in options.items() for w in ("-kdfopt", f"hex{k}:{v.hex()}" if isinstance(v, bytes) else f"{k.replace('_', '-')}:{v}")]
    return subprocess.run(["openssl", "kdf", "-binary", "-keylen", str(n), *args, name], capture_output=True, check=True).stdout

class Refused(Exception):
    pass

def small(m):
    if len(m) >= 40:
        raise Refused
    return (int.from_bytes(b"\1" + m) % 65521).to_bytes(2)

def small_mac(k, m):
    if len(k) >= 40:
        raise Refused
    k = (small(k) if len(k) > 4 else k).ljust(4, b"\0")
    return small(bytes(c ^ 0x5C for c in k) + small(bytes(c ^ 0x36 for c in k) + m))

def attempt(f):
    try:
        return x(*f())
    except Refused:
        return "fail"

def until(n, step):
    """The first n bytes of the blocks step(blocks so far)."""
    blocks = []
    while len(b"".join(blocks)) < n:
        blocks.append(step(blocks))
    return b"".join(blocks)[:n]

def cut(m, *lengths):
    return [m[sum(lengths[:i]):sum(lengths[:i + 1])] for i in range(len(lengths))]

def ike(name, H, prf, L, most):
    last = lambda b: b"".join(b[-1:])
    def plus(k, m, n):
        if n > 255 * L:
            raise Refused
        return until(n, lambda b: prf(k, last(b) + m + bytes([len(b) + 1])))
    ka = lambda k, n: until(n, lambda b: prf(k, last(b) or b"\0"))
    cipher = lambda k, n: k[:n] if n <= len(k) else ka(k, n)
    ni, nr, g, i, r, k = (some(0, most) for _ in range(6))
    for method in range(3):
        def phase1():
            seed = [lambda: prf(ni + nr, g), lambda: prf(H(ni + nr), i + r), lambda: prf(k, ni + nr)][method]()
            d = prf(seed, g + i + r + b"\0")
            a = prf(seed, d + g + i + r + b"\1")
            return seed, d, a, prf(seed, a + g + i + r + b"\2")
        out(f"IKEv1-bytes-{name}", method, s(ni, nr, g, i, r, *[k][:method == 2]), "=>", attempt(phase1))
    n, p = rng.choice([0, L - 1, L, L + 1, rng.randrange(5 * L)]), rng.randbytes(1)
    for pfs in ([], [g]):
        out(f"IKEv1-KEYMAT-bytes-{name}", n, x(p), s(k, i, ni, nr, *pfs), "=>",
            attempt(lambda: [until(n, lambda b: prf(k, last(b) + b"".join(pfs) + p + i + ni + nr))]))
    for m in (n, len(k), len(k) + 1):
        out(f"IKEv1-cipher-bytes-{name}", m, s(k), "=>", attempt(lambda: [cipher(k, m), ka(k, m)]))
    out(f"IKEv1-cipher-bytes-{name}", n, s(ni, i), "=>", attempt(lambda: [cipher(prf(ni, i), n)]))
    for a, m in ((0, n), (255 * L - 3, 3), (255 * L - 3, 4)):
        out(f"prf+-bytes-{name}", a, m, s(k, g), "=>", attempt(lambda: [plus(k, g, a + m)[a:]]))
    a, e, si, sr = rng.randrange(2 * L), rng.randrange(2 * L), rng.randbytes(8), rng.randbytes(8)
    def keys():
        ks = cut(plus(k, ni + nr + si + sr, 3 * L + 2 * a + 2 * e), L, a, a, e, e, L, L)
        return ks + cut(plus(ks[0], ni + nr, 2 * a + 2 * e), e, a, e, a)
    out(f"IKEv2-keys-bytes-{name}", a, e, x(si, sr), s(k, ni, nr), "=>", attempt(keys))

def mpint(v):
    n = next(n for n in range(1, 999) if -(256**n) // 2 <= v < 256**n // 2) if v else 0
    return n.to_bytes(4) + v.to_bytes(n, signed=True)

for _ in range(int(sys.argv[2])):
    name, py = rng.choice([("SHA-1", "sha1"), ("SHA-256", "sha256"), ("SHA-384", "sha384"), ("SHA-512", "sha512")])
    H = lambda m: hashlib.new(py, m).digest()
    L = len(H(b""))
    ike(name, H, lambda k, m: hmac.digest(k, m, py), L, 90)
    ike("small", small, small_mac, 2, rng.choice([6, 12, 22, 41]))

    secret, label, seed, a, n = some(0, 150), some(1, 20), some(0, 70), rng.randrange(50), rng.randrange(1, 90)
    ms, c, r, messages = rng.randbytes(48), rng.randbytes(32), rng.randbytes(32), some(0, 200)
    mac, key, iv = (rng.randrange(1, 33) for _ in range(3))
    for v, digest in ((name, py), ("1.0", "MD5-SHA1")):
        calls = []
        def prf(secret, seed, n):
            calls.append((secret, seed, n))
            return kdf("TLS1-PRF", n, digest=digest, secret=secret, seed=seed)
        def line(op, args, want, hashed=b""):
            pairs = md5_pairs(lambda mac, md5: [md5(hashed)] + [p_md5(mac, *call) for call in calls]) if v == "1.0" else ""
            out(f"{op}-{v}", args + pairs, "=>", x(*want))
            calls.clear()
        line("PRF", f"{x(secret, label, seed)} {a} {n}", [prf(secret, label + seed, a + n)[a:]])
        line("TLS-keys", f"{x(ms, c, r)} {mac} {key} {iv}",
             cut(prf(ms, b"key expansion" + r + c, 2 * (mac + key + iv)), mac, mac, key, key, iv, iv))
        hashed = H(messages) if v != "1.0" else hashlib.md5(messages).digest() + hashlib.sha1(messages).digest()
        line("TLS-finished", x(ms, messages),
             [hashed] + [prf(ms, e + b" finished" + hashed, 12) for e in (b"client", b"server")], messages)
    line("TLS-export", f"{x(secret[:5], c, r)} {iv}",
         [prf(secret[:5], e + b" write key" + c + r, iv) for e in (b"client", b"server")] + cut(prf(b"", b"IV block" + c + r, 2 * iv), iv, iv))
    secret, seed, n = some(0, 41), some(0, 36), rng.randrange(9)
    def p_small():
        A = [seed]
        return [until(n, lambda b: A.append(small_mac(secret, A[-1])) or small_mac(secret, A[-1] + seed))]
    out("PRF-small", x(secret, seed[:2], seed[2:]), 0, n, "=>", attempt(p_small))
    z = bytes(rng.randrange(4)) + some(0, 5)
    out("stripped", x(z), "=>", x(z.lstrip(b"\0")))
    out("halves", x(z), "=>", x(z[:-(-len(z) // 2)], z[len(z) - -(-len(z) // 2):]))
    p = rng.randrange(1, 2 ** rng.randrange(1, 70) + 1)
    g = rng.randrange(p) >> rng.randrange(20)
    out("shared-secret", p, g, "=>", x(g.to_bytes((p.bit_length() + 7) // 8)))

    z, info, n = some(1, 70), some(0, 70), rng.randrange(1, 4 * L)
    out(f"X963-{name}", x(z), n, x(info), "=>", x(kdf("X963KDF", n, digest=py, secret=z, info=info)))
    out(f"X963-{name}", x(z), n, "=>", x(kdf("X963KDF", n, digest=py, secret=z)))
    out(f"X963-{name}", x(z), L * (2**32 - 1) + rng.randrange(2), x(info), "=> fail")
    out(f"X942-{name}", x(z), n, x(info), "=>", x(kdf("X942KDF-CONCAT", n, digest=py, secret=z, info=info)))
    for i in (2**32 - 2, 2**32 - 1):
        out(f"X942-{name}", x(z), i * L + 1, 0, x(info), "=>", x(H(z + (i + 1).to_bytes(4) + info)[1:2]) if i + 1 < 2**32 else "fail")
    for total in (34, 35, 36):  # bytes of Z and SharedInfo, for the limits 39 and 40
        z = some(0, total)
        info = rng.randbytes(total - len(z))
        blocks = lambda: [until(3, lambda b: small(z + (len(b) + 1).to_bytes(4) + info))]
        out("X963-small", x(z), 3, x(info), "=>", attempt(blocks) if total + 4 < 39 else "fail")
        out("X942-small", x(z), 3, x(info), "=>", attempt(blocks))
    n, last = rng.choice([(16, 5), (24, 0x19), (32, 0x2D)])
    oid, z, ukm = bytes.fromhex("060960864801650304 01") + bytes([last]), some(1, 300), rng.randbytes(64)
    for info in ({}, {"ukm": ukm}):
        out("KEK", x(z), n, x(oid, *info.values()), "=>", x(kdf("X942KDF-ASN1", n, digest="sha1", secret=z, cekalg=f"id-aes{8 * n}-wrap", **info)))

    v = rng.choice([-1, 1]) * (rng.choice([128, 256]) ** rng.randrange(5) + rng.randrange(-2, 3))
    out("mpint", v, "=>", x(mpint(v)))
    K, h, sid, lengths = rng.getrandbits(rng.randrange(1, 600)), rng.randbytes(L), rng.randbytes(L), [rng.randrange(1, 5 * L) for _ in range(3)]
    ssh = lambda c, n: kdf("SSHKDF", n, digest=py, key=mpint(K), xcghash=h, session_id=sid, type=c)
    out(f"SSH-{name}", K, x(h, sid), *lengths, "=>", x(*(ssh(c, lengths[i // 2]) for i, c in enumerate("ABCDEF"))))
    n = rng.randrange(1, 24 * L)
    bits = int.from_bytes(ssh("C", -(-n // 8))) >> -n % 8 << -n % 8
    out(f"SSH-{name}", x(mpint(K), h, sid, b"C"), n, "=>", x(bits.to_bytes(-(-n // 8))))
    k, h, sid, n = some(0, 16), some(0, 16), some(0, 16), rng.randrange(14)
    out("SSH-small", x(k, h, sid, b"G"), 8 * n, "=>", attempt(lambda: [until(n, lambda b: small(k + h + (b"".join(b) or b"G" + sid)))]))

    key, salt, kdr = rng.randbytes(rng.choice([16, 24, 32])), rng.randbytes(14), rng.choice([0, 1, 2**24, 2 ** rng.randrange(25)])
    ctr = lambda iv, n: Cipher(algorithms.AES(key), modes.CTR(iv)).encryptor().update(bytes(n))
    def block(width, label, index):
        key_id = bytes([label]) + (index // kdr if kdr else 0).to_bytes(width // 8)
        return bytes(a ^ b for a, b in zip(key_id.rjust(14, b"\0"), salt)) + bytes(2)
    for w in (0, 32, 48):
        index, lengths = rng.getrandbits(31 if w else 48), [rng.randrange(1, 40) for _ in range(3)]
        out("SRTP", w, x(key, salt), kdr, index, *(8 * n for n in lengths), "=>",
            x(*(ctr(block(w or 48, 3 * bool(w) + i, index), n) for i, n in enumerate(lengths))))
        label, index = rng.randrange(256), rng.getrandbits(w or 48)
        out("SRTP-input", w or 48, x(salt), kdr, x(bytes([label])), index, "=>", int.from_bytes(block(w or 48, label, index)))
    out("SRTP", 0, x(key, salt), kdr, 0, 2**23 + 1, 8, 8, "=> fail")
    start, i = rng.choice([2**128 - 2, rng.getrandbits(128)]), rng.randrange(5)
    out("keystream", x(key), start, i, "=>", x(ctr(start.to_bytes(16), 80)[16 * i:][:16]))

    auth, even, odd = some(0, 80), some(0, 30), some(0, 30)
    out("TPM", x(auth, even, odd), "=>", x(hmac.digest(auth, even + odd, "sha1")))

password, engine = some(1, 70), some(0, 40)
ku = hashlib.sha1((password * 2**20)[:2**20]).digest()
out("SNMP-SHA-1", x(password, engine), "=>", x(hashlib.sha1(ku + engine + ku).digest()))
out("SNMP-small", x(password, engine), "=> fail")
