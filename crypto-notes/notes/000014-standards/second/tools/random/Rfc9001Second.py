#!/usr/bin/env python3
"""Rfc9001Second.py SEED COUNT: random inputs (Python's Mersenne Twister), with results from the package cryptography."""
import random, sys
from tls_second import *
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
rng = random.Random(int(sys.argv[1]))
some = lambda n: rng.randbytes(rng.randrange(n))

def mask(suite, hp, sample):
    if suite[1] == 3:
        return Cipher(algorithms.ChaCha20(hp, sample), None).encryptor().update(bytes(5))
    return Cipher(algorithms.AES(hp), modes.ECB()).encryptor().update(sample)[:5]

def apply(m, packet, offset):
    packet, n = bytearray(packet), packet[0] % 4 + 1
    packet[0] ^= m[0] & (0x0f if packet[0] & 0x80 else 0x1f)
    for j in range(n):
        packet[offset + j] ^= m[1 + j]
    return bytes(packet)

for _ in range(int(sys.argv[2])):
    cid = some(21)
    prk = mac("SHA-256", bytes.fromhex("38762cf7f55934b34d179ae6a4c80cadccbb7f0a"), cid)
    out("initial", x(cid), "=>", x(prk), *(x(expand("SHA-256", prk, l, b"", 32)) for l in (b"client in", b"server in")))
    suite = rng.choice(list(SUITES)[:4])
    H, n, AEAD = SUITES[suite]
    secrets = [rng.randbytes(size(H))]
    for _ in range(4):
        secrets.append(expand(H, secrets[-1], b"quic ku", b"", size(H)))
    keys = lambda g: (expand(H, secrets[g], b"quic key", b"", n), expand(H, secrets[g], b"quic iv", b"", 12))
    g, hp = rng.randrange(4), expand(H, secrets[0], b"quic hp", b"", n)
    out(f"generation-{H}", x(secrets[0]), g, "=>", x(secrets[g]))
    out("keysAt", x(suite), x(secrets[0]), g, "=>", *map(x, keys(g)), x(hp), b(g % 2))
    sample = rng.choice([rng.randbytes(16), b"\xff" * 4 + rng.randbytes(12)])
    out("mask", x(suite), x(hp), x(sample), "=>", x(mask(suite, hp, sample)))
    first, middle, pn = rng.randrange(256), some(40), rng.randrange(2 ** 62)
    length, offset = first % 4 + 1, 1 + len(middle)
    out("first", x(bytes([first])), "=>", b(first & 0x80), length, b(first & 4))
    header = bytes([first]) + middle + pn.to_bytes(8)[-length:]
    def protected(key, iv, payload):
        packet = header + AEAD(key).encrypt(nonce(iv, pn), payload, header)
        return apply(mask(suite, hp, packet[offset + 4:offset + 20]), packet, offset)
    m, packet = rng.randbytes(5), header + some(9)
    out("masked", x(m), x(packet), offset, "=>", x(apply(m, packet, offset)))
    words, payload = (x(suite), *map(x, keys(g)), x(hp)), rng.randbytes(rng.choice([4 - length, rng.randrange(4, 90)]))
    packet = protected(*keys(g), payload)
    out("sample", x(packet), offset, "=>", x(packet[offset + 4:offset + 20]))
    out("protect", *words, x(header[:offset]), pn, x(payload), "=>", x(packet))
    out("unprotect", *words, offset, pn, x(packet), "=>", x(header), pn, x(payload))
    out("unprotect", *words, offset, pn ^ 2 ** 40, x(packet), "=> fail")
    out("unprotect", *words, offset, pn, x(packet[:offset + 19]), "=> fail")
    i = rng.randrange(len(packet))
    out("unprotect", *words, offset, pn, x(packet[:i] + bytes([packet[i] ^ 1]) + packet[i + 1:]), "=> fail")
    if length < 4:
        out("protect", *words, x(header[:offset]), pn, x(bytes(3 - length)), "=> fail")
    used = g + (g % 2 != first // 4 % 2)
    out("unprotect-phase", x(suite), x(secrets[0]), g, offset, pn, x(protected(*keys(used), payload)), "=>",
        x(header), pn, x(payload))
    version, source, a, token, c = rng.randbytes(4), some(21), some(4), some(30), some(4)
    start = version + bytes([len(cid)]) + cid + bytes([len(source)]) + source
    out("longMiddle", x(version), x(cid), x(source), x(c), "=>", x(start + c))
    out("longMiddle", x(version), x(cid), x(source), x(a), x(token), x(c), "=>", x(start + a + token + c))
    retry = b"\xf0" + start + token
    tag = AESGCM(bytes.fromhex("be0c690b9f66575a1d766b54e368c84e")).encrypt(
        bytes.fromhex("461599d35d632bf2239825bb"), b"", bytes([len(cid)]) + cid + retry)
    out("retryTag", x(cid), x(retry), "=>", x(tag))
    out("retryValid", x(cid), x(retry + tag), "=> b1")
    out("retryValid", x(cid[1:] if cid else b"a"), x(retry + tag), "=> b0")
    out("retryValid", x(cid), x(tag[1:]), "=> b0")
    pairs = [(rng.randrange(5), rng.randrange(3)) for _ in range(rng.randrange(4))]
    out("monotone", *sum(pairs, ()), "=>", b(all(u[1] <= v[1] for u in pairs for v in pairs if u[0] < v[0])))
    current, pn, bit = [rng.randrange(9) for _ in range(rng.randrange(4))], rng.randrange(9), rng.randrange(2)
    for every, test in (1, all), (0, any):
        out(f"choices b{every}{bit}", g, pn, *current, "=>", *([1] if bit == g % 2 else
            [0] * test(pn < q for q in current) + [2] * test(pn > q for q in current)))
