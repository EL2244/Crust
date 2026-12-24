"""Formats for captured QUIC connections. Headers, payloads and keys are recovered here, and the captured packets
are the results."""
import hmac
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from Rfc9846 import SUITES, connections, decrypt, expand, handshake, split, x

SALT = bytes.fromhex("38762cf7f55934b34d179ae6a4c80cadccbb7f0a")

def varint(data, i):
    n = 1 << (data[i] >> 6)
    return int.from_bytes(data[i:i + n], "big") & ((1 << 8 * n - 2) - 1), i + n

def keys(suite, secret, n):
    hp = expand(secret, b"quic hp", SUITES[suite][1])
    for _ in range(n):
        secret = expand(secret, b"quic ku", len(secret))
    return expand(secret, b"quic key", SUITES[suite][1]), expand(secret, b"quic iv", 12), hp

def unprotect(suite, key, iv, hp, expected, packet, offset):
    sample = packet[offset + 4:offset + 20]
    if len(sample) < 16:
        return None
    cipher = Cipher(algorithms.ChaCha20(hp, sample), None) if suite == 4867 else Cipher(algorithms.AES(hp), modes.ECB())
    mask = cipher.encryptor().update(bytes(16) if suite == 4867 else sample)
    first = packet[0] ^ mask[0] & (0x0f if packet[0] & 0x80 else 0x1f)
    n = (first & 3) + 1
    header = bytes([first]) + packet[1:offset] + bytes(a ^ b for a, b in zip(packet[offset:offset + n], mask[1:]))
    low, size = int.from_bytes(header[offset:], "big"), 1 << 8 * n
    pn = min((p for k in (-1, 0, 1) if (p := (expected // size + k) * size + low) >= 0), key=lambda p: abs(p - expected))
    payload = decrypt(suite, key, iv, pn, packet[offset + n:], header)
    return payload and (pn, header, payload)

def crypto(payload, stream):
    """Adds the CRYPTO frames of an Initial or Handshake packet to the stream, a table from offsets to bytes."""
    i = 0
    while i < len(payload):
        t, i = varint(payload, i)
        if t in (2, 3):
            for k in range(4):
                v, i = varint(payload, i)
                count = v if k == 2 else count if k > 2 else 0
            for _ in range(2 * count + 3 * (t == 3)):
                i = varint(payload, i)[1]
        elif t == 6:
            offset, i = varint(payload, i)
            n, i = varint(payload, i)
            stream.update(enumerate(payload[i:i + n], offset))
            i += n
        elif t > 1:
            return

def whole(stream):
    n = next(i for i in range(len(stream) + 1) if i not in stream)
    return bytes(stream[i] for i in range(n))

def packets(sent, secrets):
    """Events of one connection, and at the end the handshake messages of both sides."""
    first = cid = dict(sent).get("dcid")
    expected, phase = {}, {"client": 0, "server": 0}
    streams = {(s, t): {} for s in phase for t in (0, 2)}
    for side, data in sent:
        while side in phase and data and data[0]:
            hello = whole(streams["client", 0])
            if data[0] & 0x80:
                t, d = data[0] >> 4 & 3, data[6:6 + data[5]]
                i = 7 + len(d) + data[6 + len(d)]
                if data[1:5] != b"\0\0\0\1":
                    break
                if t == 3:
                    yield "retry", first, data
                    cid = data[7 + len(d):i] if cid == first else cid  # Only the first Retry packet counts.
                    break
                if t == 0:
                    first, cid = (d, d) if cid is None else (first, cid)
                    n, i = varint(data, i)
                    i += n
                n, i = varint(data, i)
                packet, data, offsets, updates = data[:i + n], data[i + n:], [i], [0]
                if t == 0:
                    s = hmac.digest(SALT, cid, "sha256")
                    both = expand(s, b"client in", 32), expand(s, b"server in", 32)
                    yield "initial", cid, both
                    found = [both[side == "server"]]
                else:
                    found = secrets(side.upper() + ("_EARLY" if t == 1 else "_HANDSHAKE") + "_TRAFFIC_SECRET", hello)
            else:
                t, packet, data, offsets = 1, data, b"", range(1, 22)
                updates = [n for n in (phase[side], phase[side] + 1, phase[side] - 1) if n >= 0]
                found = secrets(side.upper() + "_TRAFFIC_SECRET_0", hello)
            e = expected.get((side, t), 0)
            for suite, secret, n, offset in ((S, s, n, o) for s in found for S in list(SUITES)[:4 if t else 1]
                                             if SUITES[S][2] == len(s) for n in updates for o in offsets):
                if r := unprotect(suite, *keys(suite, secret, n), e, packet, offset):
                    yield "packet", suite if t else 0, secret, n, e, offset, packet, *r
                    expected[side, t] = max(e, r[0] + 1)
                    phase[side] = max(phase[side], n)
                    if t != 1:
                        crypto(r[2], streams[side, t])
                    break
    yield "handshake", *(whole(streams[s, 0]) + whole(streams[s, 2]) for s in phase)

def events(path):
    for sent, secrets in connections(path):
        for kind, *e in packets(sent, secrets):
            yield kind, e, secrets, dict(sent).get("private")

def capture(path):
    for kind, e, *_ in events(path):
        if kind == "retry":
            yield f"retry-valid {x(e[0])} {x(e[1])} => b1"
        elif kind == "initial":
            yield f"initial-secrets {x(e[0])} => {x(e[1][0])} {x(e[1][1])}"
        elif kind == "packet":
            suite, secret, n, expected, offset, packet, pn, header, payload = e
            k = " ".join(map(x, keys(suite or 4865, secret, n)))
            if n == 0:
                yield f"keys {suite} {x(secret)} => {k}"
            yield f"updated-protect {suite} {x(secret)} {n} {pn} {x(header)} {x(payload)} {offset} => {x(packet)}"
            yield f"unprotect {suite} {k} {expected} {x(packet)} {offset} => {pn} {x(header)} {x(payload)}"
        elif e[0]:
            yield f"PermittedSessionId {x(next(split(e[0], 1, 4))[4:])} => b1"

def messages(path):
    for kind, e, secrets, private in events(path):
        if kind == "handshake" and e[0] and e[1]:
            yield from handshake(*e, secrets, private)

once = lambda f: lambda path: dict.fromkeys(f(path))
FORMATS = {"quic-capture": once(capture), "quic-handshake": once(messages)}
