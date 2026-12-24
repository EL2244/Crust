#!/usr/bin/env python3
"""Rfc9001.py SEED COUNT: vectors on random inputs from the package aioquic, if it is installed. It lacks CCM, for
which a packet is computed here from the text. Packet numbers are decoded by search, as 17.1 of RFC 9000 says."""
import random, sys
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESCCM
try:
    from aioquic.quic import crypto, packet
    from aioquic.tls import CipherSuite
except ImportError:
    crypto = None
rng = random.Random(int(sys.argv[1]))
x = lambda s: "x" + s.hex()
xor = lambda a, b: bytes(i ^ j for i, j in zip(a, b))

def lines(suite, keys, pn, header, payload, offset, whole):
    n, keys = len(header) - offset, f"{suite} " + " ".join(map(x, keys))
    expected, i = max(0, pn + rng.choice([0, -2 ** (8 * n - 1), 2 ** (8 * n - 1) - 1])), rng.randrange(len(whole))
    print(f"protect {keys} {pn} {x(header)} {x(payload)} {offset} => {x(whole)}")
    print(f"protect {keys} {pn} {x(header)} {x(payload)} {offset + rng.choice([-1, 1])} => fail")
    print(f"protect {keys} {pn ^ 1 << rng.randrange(8 * n)} {x(header)} {x(payload)} {offset} => fail")
    print(f"unprotect {keys} {expected} {x(whole)} {offset} => {pn} {x(header)} {x(payload)}")
    print(f"unprotect {keys} {pn + 2 ** (8 * n)} {x(whole)} {offset} => fail")
    print(f"unprotect {keys} {pn} {x(whole[:i] + bytes([whole[i] ^ 1 << rng.randrange(8)]) + whole[i + 1:])} {offset} => fail")
    print(f"unprotect {keys} {pn} {x(whole[:offset + 19])} {offset} => fail")

for i in range(int(sys.argv[2])):
    n, bits = i % 4 + 1, 8 * (i % 4 + 1)
    e = rng.choice([0, rng.getrandbits(bits), rng.getrandbits(62), 2 ** 62 - 1 - rng.getrandbits(bits + 1)])
    for t in rng.getrandbits(bits), (e + 2 ** (bits - 1)) % 2 ** bits, (e + 2 ** (bits - 1) + 1) % 2 ** bits, 0, 2 ** bits - 1:
        near = [c for k in (1, 0, -1) if 0 <= (c := ((e >> bits) + k << bits) + t) < 2 ** 62]
        print(f"DecodePacketNumber {e} {t} {bits} => {min(near, key=lambda c: abs(c - e))}")
    pn, start = rng.getrandbits(rng.choice([7, 30, 62])), rng.randbytes(rng.choice([1, 9, 21, 40]))
    header = bytes([start[0] & 0xfc | n - 1]) + start[1:] + (pn % 2 ** bits).to_bytes(n)
    payload = rng.randbytes(rng.choice([4 - n, 5 - n, rng.randrange(4, 100)]))
    k, iv, hp = rng.randbytes(16), rng.randbytes(12), rng.randbytes(16)
    body = AESCCM(k).encrypt(xor(iv, pn.to_bytes(12)), payload, header)
    mask = Cipher(algorithms.AES(hp), modes.ECB()).encryptor().update(body[4 - n:20 - n])
    first = header[0] ^ mask[0] & (0x0f if header[0] & 0x80 else 0x1f)
    lines(0x1304, (k, iv, hp), pn, header, payload, len(start), bytes([first]) + start[1:] + xor(header[-n:], mask[1:]) + body)
    if crypto:
        suite = CipherSuite(0x1301 + i % 3)
        secret, context = rng.randbytes(48 if i % 3 == 1 else 32), crypto.CryptoContext()
        context.setup(cipher_suite=suite, secret=secret, version=1)
        keys = crypto.derive_key_iv_hp(cipher_suite=suite, secret=secret, version=1)
        print(f"keys {suite.value} {x(secret)} =>", *map(x, keys))
        lines(suite.value, keys, pn, header, payload, len(start), context.encrypt_packet(header, payload, pn))
        sender = context
        for N in 1, 2, 3:
            context = crypto.next_key_phase(context)
            print(f"update {suite.value} {x(secret)} {N} => {x(context.secret)} b{context.key_phase}")
            crypto.apply_key_phase(sender, context, "")
            print(f"updated-protect {suite.value} {x(secret)} {N} {pn} {x(header)} {x(payload)} {len(start)} =>",
                  x(sender.encrypt_packet(header, payload, pn)))
        cid, pair = rng.randbytes(rng.choice([0, 8, 20])), crypto.CryptoPair()
        pair.setup_initial(cid, is_client=True, version=1)
        print(f"initial-secrets {x(cid)} => {x(pair.send.secret)} {x(pair.recv.secret)}")
        tag = packet.get_retry_integrity_tag(payload, cid, version=1)
        print(f"retry-tag {x(cid)} {x(payload)} => {x(bytes([len(cid)]) + cid + payload)} {x(tag)}")
        print(f"retry-valid {x(cid)} {x(payload + tag)} => b1\nretry-valid {x(cid)} {x(payload + tag[:-1])} => b0")
