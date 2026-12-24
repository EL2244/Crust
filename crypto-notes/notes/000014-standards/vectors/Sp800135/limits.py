#!/usr/bin/env python3
"""Usage: ./limits.py > limits.vec; ./limits.py long > long/limits.vec (PyCryptodome 4.6.0)
Each function at and past the limits on its inputs, computed from the text. Strings of bits are drawn by Python's
Mersenne Twister, SHA-1 is from hashlib and AES from PyCryptodome."""
import hashlib, random, sys
from Crypto.Cipher import AES
x = lambda *s: " ".join("x" + t.hex() for t in s)
zeros, fill = lambda n: "x" + "00" * n, lambda n: "x" + "5a" * n

key, salt = bytes(range(16)), bytes(range(14))
master = x(key, salt)
stream = lambda IV, n: AES.new(key, AES.MODE_CTR, nonce=b"", initial_value=IV).encrypt(bytes(n))
derive = lambda label, width, n: stream(((int.from_bytes(salt) ^ label << width) << 16).to_bytes(16), n)
def snmp(password, engine):
    Ku = hashlib.sha1((password * 2 ** 20)[:2 ** 20]).digest()
    print("SNMP", x(password, engine), "=>", x(hashlib.sha1(Ku + engine + Ku).digest()))

if sys.argv[1:] == ["long"]:
    print("# A password of one byte")
    snmp(b"a", bytes(11) + b"\2")
    print("# Outputs of 2^23 bits")
    print("SRTP-keystream-end", x(key, key), 2 ** 23, "=>", x(stream(key, 2 ** 20)[-48:]))
    print("SRTP-PRF-end", x(key), 2 ** 23, x(salt), "=>", x(derive(0, 48, 2 ** 20)[-48:]))
    for op in "SRTP", "SRTP-derive":
        print(op + "-end", master, 0, zeros(6), "x01", 2 ** 23, "=>", x(derive(1, 48, 2 ** 20)[-48:]))
    for j in range(3):
        n = [2 ** 20 if i == j else 1 for i in range(3)]
        for op, index, first, width in ("SRTP", "0 " + zeros(6), 0, 48), ("SRTCP", "32 0 " + zeros(4), 3, 32):
            print(op + "-keys-end", master, index, *(8 * m for m in n), "=>",
                  x(*(derive(first + i, width, n[i])[-48:] for i in range(3))))
    sys.exit()

rng = random.Random(135)
draw = lambda n: "".join(rng.choice("01") for _ in range(n))
b = lambda *s: " ".join("b" + t for t in s)
packed = lambda *s: x(*(int("0" + t + "0" * (-len(t) % 8), 2).to_bytes(-(-len(t) // 8)) for t in s))
octet = lambda n: format(n, "08b")

def H(m, L=3):
    assert len(m) < 256
    return format(int("1" + m, 2) % (2 ** 24 - 5) % 2 ** (8 * L), f"0{8 * L}b")
def prf(k, m, B=8, L=3):
    k = (H(k) if len(k) > 8 * B else k).ljust(8 * B, "0")
    pad = lambda c: "".join("01"[u != v] for u, v in zip(k, octet(c) * B))
    return H(pad(0x5c) + H(pad(0x36) + m, L), L)
def plus(k, S, n):
    assert n <= 255 * 24 and 64 + 24 + len(S) + 8 < 256
    T = [""]
    for i in range(1, -(-n // 24) + 1):
        T.append(prf(k, T[-1] + S + octet(i)))
    return "".join(T)[:n]
def dae(k, g, I, R):
    d = prf(k, g + I + R + octet(0))
    a = prf(k, d + g + I + R + octet(1))
    return d, a, prf(k, a + g + I + R + octet(2))
def chain(k, first, S, n):
    """Two blocks of K1 | K2 | …"""
    K1 = prf(k, first + S)
    return (K1 + prf(k, K1 + S))[:n]
def keys(k, i, r, I, R, a, e):
    s, lengths = plus(k, i + r + I + R, 72 + 2 * a + 2 * e), [24, a, a, e, e, 24, 24]
    return tuple(s[sum(lengths[:t]):sum(lengths[:t + 1])] for t in range(7))

def case(op, f, *cases, show=b):
    """A case has the lengths of the strings to draw, and then numbers."""
    for lengths, *numbers in cases:
        s = [draw(n) for n in lengths]
        try:
            result = f(*s, *numbers)
            result = packed(*result) if isinstance(result, tuple) else packed(result)
        except AssertionError:
            result = "fail"
        print(op + "-small", show(*s), *numbers, "=>", result)

print("# HMAC on bits, with the small function of the runner: blocks of 64 bits, outputs of 24, fewer than 256 bits")
for d in 0, 1:
    case("HMAC", prf, [(255 + d, 9)], [(9, 191 + d)])
    for op in "IKEv1-signature", "IKEv2-SKEYSEED":
        case(op, lambda i, r, g: prf(i + r, g), [(200, 55 + d, 9)], [(9, 7, 191 + d)])
    case("IKEv1-encryption", lambda i, r, I, R: prf(H(i + r), I + R), [(200, 55 + d, 9, 7)], [(9, 7, 100, 91 + d)])
    case("IKEv1-preshared", lambda k, i, r: prf(k, i + r), [(255 + d, 9, 7)], [(9, 100, 91 + d)])
    case("IKEv1-dae", dae, [(24, 100, 50, 9 + d)])
    case("IKEv1-KEYMAT", lambda k, g, p, S, i, r, n: chain(k, "", g + p + S + i + r, n), [(24, 90, 8, 32, 20, 17 + d), 30],
         show=lambda k, g, p, *s: f"{b(k, g)} {packed(p)} {b(*s)}")
    case("IKEv2-prf+", plus, [(255 + d, 9), 30], [(9, 159 + d), 30], [(9, 9), 6120 + d])
    case("IKEv2-keys", keys, [(255 + d, 9, 7, 64, 64), 5, 3], [(24, 20, 11 + d, 64, 64), 5, 3], [(24, 9, 7, 64, 64), 3000, 24 + d])
    case("IKEv2-KEYMAT", lambda k, g, i, r, n: plus(k, g + i + r, n), [(24, 100, 50, 9 + d), 30], [(24, 5, 6, 7), 6120 + d])
    case("IKEv2-rekey", lambda k, g, i, r: prf(k, g + i + r), [(24, 100, 50, 41 + d)])
for B, L in (6, 1), (7, 7):
    k, m = draw(9), draw(7)
    print(f"HMAC-small-{B}-{L}", b(k, m), "=>", packed(prf(k, m, B, L)))
rng.seed(2409)
for d in 0, 1:
    case("IKEv1-Ke", lambda N, C, n: chain(prf(N, C), octet(0), "", n), [(255 + d, 9), 30], [(9, 191 + d), 30])

print("# A hash function that is zero, with blocks of 8 bytes, outputs of 3 and a limit on messages")
for d in 0, 1:
    def line(op, limit, count, *args, n):
        """Numbers in a list stand for strings of these lengths."""
        args = (" ".join(map(fill, a)) if isinstance(a, list) else a for a in args)
        print(f"{op}-table 8 3 {limit} {count}", *args, "=>", "fail" if d else zeros(n))
    line("TLS-A", 40, 3, [39 + d, 2], 1, n=3)
    line("TLS-A", 40, 3, [2, 31 + d], 1, n=3)
    line("TLS-P", 40, 3, [39 + d, 2], 4, n=4)
    line("TLS-P", 40, 3, [2, 28 + d], 4, n=4)
    line("TLS12-PRF", 40, 4, [39 + d, 2, 2], 4, n=4)
    line("TLS12-PRF", 40, 4, [2, 20, 8 + d], 4, n=4)
    line("TLS12-master", 100, 3, [99 + d, 32, 32], n=48)
    line("TLS12-master", 89 - d, 3, [9, 32, 32], n=48)
    line("TLS12-key-block", 89 - d, 4, [48, 32, 32], 4, n=4)
    line("TLS12-extended", 60, 2, [59 + d, 2], n=48)
    line("TLS12-extended", 60, 2, [2, 26 + d], n=48)
    line("TLS12-session-hash", 40, 1, [39 + d], n=3)
    print("TLS-partition 1 2 3", fill(12 - d), "=>", "fail" if d else " ".join(map(fill, (1, 1, 2, 2, 3, 3))))
    print(f"TLS-label x{127 + d:02x} =>", "fail" if d else "x7f")
    line("KEK", 40, 3, [18 + d], "x2a", 4, n=4)
    line("SSH", 40, 5, [10, 10], "x41", [18 + d], 4, n=1)
    line("SSH", 40, 5, [10, 10], "x41", [2], 160 + d, n=20)
    line("SSH-key", 40, 5, 1, [10], "x41", [23 + d], 1, n=1)
    line("SSH-key", 40, 5, 1, [10], "x41", [2], 25 + d, n=25)
    line("SSH-extend", 40, 4, [10, 10, 0], 20 + d, n=20)
    line("SNMP-Kul", 40, 2, [3, 33 + d], n=3)
print(f"KEK-table 8 3 40 3 x5a x2a {2 ** 29} => fail\nKM-table 8 3 40 4 x5a x2a {3 * (2 ** 32 - 1) + 1} x => fail")
print("KEK-table 8 3 40 3 x5a x2a 0 => x")

print("# Empty passwords, and the rates, widths and lengths of SRTP")
print("SNMP x", fill(5), "=> fail\nSNMP-derived x => fail")
snmp(b"Z" * 8, b"Z" * 100)
bit = lambda label, width: f"x{derive(label, width, 1)[0] & 128:02x}"
for op in "SRTP", "SRTP-derive":
    for rate, width, n in [(r, 6, 8) for r in (3, 6, 2 ** 25)] + [(0, w, 8) for w in (3, 5, 7)] + [(0, 6, 0), (0, 6, 2 ** 23 + 1)]:
        print(op, master, rate, zeros(width), "x00", n, "=> fail")
    print(op, master, 0, zeros(6), "x00 1 =>", bit(0, 48))
for n in 0, 2 ** 23 + 1:
    print("SRTP-PRF", x(key), n, x(salt), "=> fail")
    for lengths in (n, 8, 8), (8, n, 8), (8, 8, n):
        print("SRTP-keys", master, 0, zeros(6), *lengths, "=> fail")
        print("SRTCP-keys", master, 32, 0, zeros(4), *lengths, "=> fail")
for width in 31, 33, 47, 49:
    print("SRTCP-keys", master, width, 0, zeros(4), "8 8 8 => fail")
print("SRTP-PRF", x(key), 1, x(salt), "=>", bit(0, 48))
print("SRTP-keys", master, 0, zeros(6), "1 1 1 =>", *(bit(j, 48) for j in range(3)))
print("SRTCP-keys", master, 32, 0, zeros(4), "1 1 1 =>", *(bit(j + 3, 32) for j in range(3)))
print("SRTP-keystream", x(key, b"\xff" * 16), "256 =>", x(AES.new(key, AES.MODE_ECB).encrypt(b"\xff" * 16 + bytes(16))))
for rate, width in (0, 3), (0, 5), (0, 7), (3, 6):
    print("SRTP-input", x(salt), rate, zeros(width), "x00 => fail")
print("SRTP-keystream", x(key, key), 2 ** 23 + 1, "=> fail\nSRTP-keystream", x(key, key), "0 => x")
print("DIV x123456 0 => x000000\nDIV x123456 1 => x123456\nTLS-halves x => x x\nTLS-pre-master x0000 => x")
print("IKEv2-child 8 16 x010203040506 => x01 x0203 x04 x0506\nIKEv2-child 8 16 b" + "0" * 47, "=> fail")
for p, v in (255, 254), (255, 255), (256, 255), (65535, 1), (65536, 1), (127, 1), (128, 1):
    print("IKEv2-secret", p, v, "=>", x(v.to_bytes(-(-p.bit_length() // 8))) if v < p else "fail")
