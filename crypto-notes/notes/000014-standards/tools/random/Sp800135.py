#!/usr/bin/env python3
"""Sp800135.py SEED COUNT: vectors on random inputs. The functions of TLS, SSH and RFC 2631 and prf+ (HKDF-Expand)
are those of the openssl command. The others are put together here from Python's hmac and hashlib and from AES."""
import hashlib, hmac, os, random, subprocess, sys
from Crypto.Cipher import AES
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "convert"))
from Sp800135 import md5_pairs
rng = random.Random(int(sys.argv[1]))  # Python's Mersenne Twister
rand = lambda *lengths: rng.randbytes(rng.choice(lengths))
x = lambda *strings: " ".join("x" + s.hex() for s in strings)
cut = lambda s, n: (int.from_bytes(s, "big") >> 8 * len(s) - n << -n % 8).to_bytes(-(-n // 8), "big")  # n bits
split = lambda s, lengths: (s[sum(lengths[:i]):sum(lengths[:i + 1])] for i in range(len(lengths)))
WRAPS = {"AES-128-WRAP": (16, "608648016503040105"), "AES-192-WRAP": (24, "608648016503040119"),
         "AES-256-WRAP": (32, "60864801650304012d"), "DES3-WRAP": (24, "2a864886f70d0109100306")}

def openssl(kdf, n, *options, **values):
    options = list(options) + [f"hex{k.replace('__', '-')}:{v.hex()}" for k, v in values.items() if v is not None]
    return subprocess.run(["openssl", "kdf", "-binary", "-keylen", str(n), *(y for o in options for y in ("-kdfopt", o)),
                           kdf], capture_output=True, check=True).stdout

def ike(op, name, L):
    prf = lambda k, m: hmac.digest(k, m, name)
    plus = lambda k, S, n: openssl("HKDF", n, f"digest:{name}", "mode:EXPAND_ONLY", key=k, info=S)
    i, r, g, I, R, k = rand(8, 40, 256), rand(8, 24, 256), rand(28, 256), rand(8), rand(8), rand(L)
    print(f"HMAC-{op} {x(i, g)} => {x(prf(i, g))}")
    print(f"IKEv1-signature-{op} {x(i, r, g)} => {x(prf(i + r, g))}")
    print(f"IKEv1-encryption-{op} {x(i, r, I, R)} => {x(prf(hashlib.new(name, i + r).digest(), I + R))}")
    print(f"IKEv1-preshared-{op} {x(g, i, r)} => {x(prf(g, i + r))}")
    d = prf(k, g + I + R + b"\0")
    a = prf(k, d + g + I + R + b"\1")
    print(f"IKEv1-dae-{op} {x(k, g, I, R)} => {x(d, a, prf(k, a + g + I + R + bytes([2])))}")
    n, q, p, SPI = rng.randrange(32 * L), rng.choice([g, b""]), rand(1), rand(4)
    K, Ka = [prf(k, q + p + SPI + i + r)], [prf(k, b"\0")]
    for _ in range(3):
        K.append(prf(k, K[-1] + q + p + SPI + i + r))
        Ka.append(prf(k, Ka[-1]))
    print(f"IKEv1-KEYMAT-{op} {x(k, q, p, SPI, i, r)} {n} => {x(cut(b''.join(K), n))}")
    print(f"IKEv1-Ka-{op} {x(k)} {n} => {x(cut(b''.join(Ka), n))}")
    for m in n, 8 * L, 8 * L + 1:
        print(f"IKEv1-key-{op} {x(k)} {m} => {x(cut(k if m <= 8 * L else b''.join(Ka), m))}")
    Ne = prf(i, I)
    K1 = prf(Ne, b"\0")
    for m in rng.randrange(8 * L + 1), rng.randrange(8 * L + 1, 16 * L):
        print(f"IKEv1-Ke-{op} {x(i, I)} {m} => {x(cut(Ne if m <= 8 * L else K1 + prf(Ne, K1), m))}")
    print(f"IKEv2-SKEYSEED-{op} {x(i, r, g)} => {x(prf(i + r, g))}")
    print(f"IKEv2-prf+-{op} {x(g, i)} {n} => {x(cut(plus(g, i, 4 * L), n))}")
    a, e, seed = rng.randrange(1, 65), rng.randrange(1, 37), rand(20, L)
    keys = split(plus(seed, i + r + I + R, 3 * L + 2 * a + 2 * e), [L, a, a, e, e, L, L])
    print(f"IKEv2-keys-{op} {x(seed, i, r, I, R)} {8 * a} {8 * e} => {x(*keys)}")
    print(f"IKEv2-child {8 * e} {8 * a} {x(g)} =>", x(*split(g, [e, a, e, a])) if 2 * e + 2 * a <= len(g) else "fail")
    modulus = rng.getrandbits(rng.choice([255, 256, 257, 521])) | 1
    secret = rng.randrange(modulus) >> rng.choice([0, 9])
    print(f"IKEv2-secret {modulus} {secret} => {x(secret.to_bytes(-(-modulus.bit_length() // 8), 'big'))}")
    print(f"IKEv2-KEYMAT-{op} {x(k, q, i, r)} {n} => {x(cut(plus(k, q + i + r, 4 * L), n))}")
    print(f"IKEv2-rekey-{op} {x(k, g, i, r)} => {x(prf(k, g + i + r))}")

def tls(form, name):
    PRF = lambda secret, seed, n: openssl("TLS1-PRF", n, f"digest:{name}", secret=secret, seed=seed)
    def line(op, args, secret, seed, n):
        pairs = md5_pairs(secret, seed, n) if name == "MD5-SHA1" else ""
        print(f"{form.format(op)} {args}{pairs} => {x(PRF(secret, seed, n))}")
    pre, label, seed, n = rand(1, 47, 48, 127, 128, 129, 200), rand(0, 12), rand(1, 36, 64), rng.randrange(1, 100)
    master, c, s = rand(48), rand(32), rand(32)
    line("PRF", f"{x(pre, label, seed)} {n}", pre, label + seed, n)
    line("master", x(pre, c, s), pre, b"master secret" + c + s, 48)
    line("key-block", f"{x(master, s, c)} {n}", master, b"key expansion" + s + c, n)
    line("extended", x(pre, seed), pre, b"extended master secret" + seed, 48)

def hashed(op, name, L):
    secret, seed, n = rand(1, 48, 200), rand(1, 77), rng.randrange(1, 5 * L)
    A = [seed]
    for _ in range(3):
        A.append(hmac.digest(secret, A[-1], name))
    print(f"TLS-A-{op} {x(secret, seed)} 3 => {x(*A[1:])}")
    print(f"TLS-P-{op} {x(secret, seed)} {n} => {x(openssl('TLS1-PRF', n, f'digest:{name}', secret=secret, seed=seed))}")
    print(f"TLS12-session-hash-{op} {x(seed)} => {x(hashlib.new(name, seed).digest())}")
    wrap, A = rng.choice(list(WRAPS)), rng.choice([None, rand(64)])
    KEK = openssl("X942KDF-ASN1", WRAPS[wrap][0], f"digest:{name}", f"cekalg:{wrap}", secret=secret, partyu__info=A)
    print(f"KEK-{op} {x(secret)} x{WRAPS[wrap][1]} {len(KEK)}{' ' + x(A) if A else ''} => {x(KEK)}")
    K, H, X, session = rng.getrandbits(rng.choice([255, 256, 2048])), rand(L), rng.choice("ABCDEF"), rand(20, L)
    data = K.to_bytes(K.bit_length() // 8 + 1, "big")
    mpint = len(data).to_bytes(4, "big") + data
    key = openssl("SSHKDF", n, f"digest:{name}", f"type:{X}", key=mpint, xcghash=H, session_id=session)
    bits = 8 * n - rng.randrange(8)
    print(f"SSH-{op} {x(mpint, H, X.encode(), session)} {bits} => {x(cut(key, bits))}")
    print(f"SSH-key-{op} {K} {x(H, X.encode(), session)} {n} => {x(key)}")
    print(f"SSH-extend-{op} {x(mpint, H, key[:L])} {n} => {x(key)}")
    print(f"SNMP-Kul-{op} {x(H, seed)} => {x(hashlib.new(name, H + seed + H).digest())}")

def srtp():
    k, salt, kdr = rand(16, 24, 32), rand(14), rng.choice([0, 1 << rng.randrange(25), 1 << 24])
    stream = lambda IV, n: cut(AES.new(k, AES.MODE_CTR, nonce=b"", initial_value=IV).encrypt(bytes(n // 8 + 1)), n)
    start = lambda w, index, label: \
        (((label << w | (index // kdr if kdr else 0)) ^ int.from_bytes(salt, "big")) << 16).to_bytes(16, "big")
    derive = lambda w, index, label, n: stream(start(w, index, label), n)
    block, n, lengths = rand(16), rng.randrange(1, 700), [rng.randrange(1, 300) for _ in range(3)]
    print(f"AES {x(k, block)} => {x(AES.new(k, AES.MODE_ECB).encrypt(block))}")
    print(f"SRTP-keystream {x(k, block)} {n} => {x(stream(block, n))}")
    print(f"SRTP-PRF {x(k)} {n} {x(salt)} => {x(stream(salt + bytes(2), n))}")
    for w in 48, 32:
        index, label, rtcp = rng.getrandbits(w), rng.randrange(256), rng.getrandbits(31)
        print(f"DIV x{index:0{w // 4}x} {label} => x{index // label if label else 0:0{w // 4}x}")
        print(f"SRTP-input {x(salt)} {kdr} x{index:0{w // 4}x} x{label:02x} => {x(start(w, index, label))}")
        for op in "SRTP", "SRTP-derive":
            print(f"{op} {x(k, salt)} {kdr} x{index:0{w // 4}x} x{label:02x} {n} => {x(derive(w, index, label, n))}")
        print(f"SRTCP-keys {x(k, salt)} {w} {kdr} x{rtcp:08x}", *lengths, "=>",
              x(*(derive(w, rtcp, 3 + j, l) for j, l in enumerate(lengths))))
    index = rng.getrandbits(48)
    print(f"SRTP-keys {x(k, salt)} {kdr} x{index:012x}", *lengths, "=>",
          x(*(derive(48, index, j, l) for j, l in enumerate(lengths))))

for count in range(int(sys.argv[2])):
    op = rng.choice(["SHA-1", "SHA-224", "SHA-256", "SHA-384", "SHA-512"])
    name = op.replace("-", "")
    ike(op, name, hashlib.new(name).digest_size)
    hashed(op, name, hashlib.new(name).digest_size)
    tls("TLS10-{}", "MD5-SHA1")
    tls("TLS12-{}-" + op, name)
    for approved in "SHA256", "SHA384", "SHA512":
        tls(approved + "-{}", approved)
    srtp()
    M, lengths, i = bytes(rng.randrange(3)) + rand(5, 40), [rng.randrange(9) for _ in range(3)], rng.getrandbits(99) - 2 ** 98
    print(f"TLS10-session-hash {x(M, M, hashlib.md5(M).digest())} => {x(hashlib.md5(M).digest() + hashlib.sha1(M).digest())}")
    print(f"TLS-pre-master {x(M)} => {x(M.lstrip(bytes(1)))}")
    print(f"TLS-halves {x(M)} => {x(M[:-(-len(M) // 2)], M[len(M) // 2:])}")
    block = rand(48, 60)
    print("TLS-partition", *lengths, x(block), "=>", x(*split(block, [l for l in lengths for _ in "cs"])))
    data = i.to_bytes((i + (i < 0)).bit_length() // 8 + 1, "big", signed=True)
    print(f"mpint {i} => {x(len(data).to_bytes(4, 'big') + data)}")
    print(f"string {x(M)} => {x(len(M).to_bytes(4, 'big') + M)}")
    a, e, o = rand(20), rand(20), rand(20)
    print(f"TPM {x(a, e, o)} => {x(hmac.digest(a, e + o, 'sha1'))}")
    if count == 0:
        password, engine = rand(8, 77, 1000), rand(5, 32)
        Ku = hashlib.sha1((password * 2 ** 17)[:2 ** 20]).digest()
        print(f"SNMP {x(password, engine)} => {x(hashlib.sha1(Ku + engine + Ku).digest())}")
