"""What the scripts for the second texts of RFC 9846, RFC 10024 and RFC 9001 share."""
import hashlib, hmac
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ec, ed448, ed25519, rsa
from cryptography.hazmat.primitives.ciphers.aead import AESCCM, AESGCM, ChaCha20Poly1305
from cryptography.hazmat.primitives.kdf.hkdf import HKDFExpand
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

out = lambda *words: print(*words)
x = lambda s: "fail" if s is None else "x" + s.hex()
b = lambda v: f"b{int(bool(v))}"
number = lambda n: n.to_bytes((n.bit_length() + 7) // 8)

# Types: a number is uintN, a list is a structure, and a tuple begins with the kind.
const, block, string = (lambda *a: ("const", *a)), (lambda n: ("block", n)), (lambda *a: ("string", *a))
array, vector = (lambda *a: ("array", *a)), (lambda *a: ("vector", *a))
K16, K24 = 2 ** 16 - 1, 2 ** 24 - 1
extensions = lambda floor: vector(floor, K16, [2, string(0, K16)])
share = [2, string(1, K16)]
TYPES = {"uint8": 1, "uint16": 2, "uint24": 3, "uint32": 4, "uint64": 8, "Datum": block(3), "Data": array(9, block(3)),
         "mandatory": string(300, 400), "longer": vector(0, 800, 2), "Color": 1, "Taste": 2, "Mood": 1,
         "Handshake": [1, string(0, K24)], "HkdfLabel": [2, string(7, 255), string(0, 255)],
         "Record": [1, 2, string(0, K16)]}
BODIES = {1: [const(2, 0x0303), block(32), string(0, 32), vector(2, K16 - 1, array(2, 1)), string(1, 255), extensions(7)],
          2: [const(2, 0x0303), block(32), string(0, 32), array(2, 1), const(1, 0), extensions(6)],
          4: [4, 4, string(0, 255), string(1, K16), extensions(0)], 5: [], 8: extensions(0),
          11: [string(0, 255), vector(0, K24, [string(1, K24), extensions(0)])],
          13: [string(0, 255), extensions(0)], 15: [2, string(0, K16)], 20: block(32), 24: 1}
EXTENSIONS = {(10, 1): vector(2, K16, 2), (10, 8): vector(2, K16, 2), (13, 1): vector(2, K16 - 1, 2),
              (13, 13): vector(2, K16 - 1, 2), (50, 1): vector(2, K16 - 1, 2),
              (41, 1): [vector(7, K16, [string(1, K16), 4]), vector(33, K16, string(32, 255))], (41, 2): 2,
              (42, 1): [], (42, 4): 4, (42, 8): [], (43, 1): vector(2, 254, 2), (43, 2): 2, (43, 6): 2,
              (44, 1): string(1, K16), (44, 6): string(1, K16), (45, 1): vector(1, 255, 1),
              (47, 13): vector(3, K16, string(1, K16)), (48, 13): vector(0, K16, [string(1, 255), string(0, K16)]),
              (49, 1): [], (51, 1): vector(0, K16, share), (51, 2): share, (51, 6): 2}

def take(n, s):
    if n > len(s):
        raise ValueError
    return s[:n], s[n:]

def read(T, s):
    """The words for the value at the start of s, and the rest."""
    if isinstance(T, int):
        v, s = take(T, s)
        return [int.from_bytes(v)], s
    if isinstance(T, list):
        words = []
        for U in T:
            w, s = read(U, s)
            words += w
        return words, s
    if T[0] == "const":
        (v,), s = read(T[1], s)
        if v != T[2]:
            raise ValueError
        return [], s
    n = T[1]
    if T[0] in ("string", "vector"):
        (n,), s = read(len(number(T[2])), s)
        if not T[1] <= n <= T[2]:
            raise ValueError
    inner, s = take(n, s)
    if T[0] in ("block", "string"):
        return [x(inner)], s
    words = [0]
    while inner:
        w, inner = read(T[-1], inner)
        words = [words[0] + 1] + words[1:] + w
    return words, s

def parse(T, s):
    try:
        words, rest = read(T, s)
        return ["fail"] if rest else words
    except ValueError:
        return ["fail"]

def both(op, T, s):
    """Lines for reading s and, if it is legal, for writing it."""
    words = parse(T, s)
    out("parse-" + op, x(s), "=>", *words)
    if words != ["fail"]:
        out("write-" + op, *words, "=>", x(s))

HASH = {"SHA-256": hashes.SHA256(), "SHA-384": hashes.SHA384()}
digest = lambda H, m: hashlib.new(HASH[H].name, m).digest()
mac = lambda H, k, m: hmac.digest(k, m, HASH[H].name)
size = lambda H: HASH[H].digest_size

def expand(H, secret, label, context, n):
    info = n.to_bytes(2) + bytes([6 + len(label)]) + b"tls13 " + label + bytes([len(context)]) + context
    return HKDFExpand(HASH[H], n, info).derive(secret) if n else b""

SUITES = {b"\x13\x01": ("SHA-256", 16, AESGCM), b"\x13\x02": ("SHA-384", 32, AESGCM),
          b"\x13\x03": ("SHA-256", 32, ChaCha20Poly1305), b"\x13\x04": ("SHA-256", 16, AESCCM),
          b"\x13\x05": ("SHA-256", 16, lambda k: AESCCM(k, 8))}
nonce = lambda iv, n: bytes(u ^ v for u, v in zip(iv, n.to_bytes(len(iv))))
CURVES = {0x17: ec.SECP256R1(), 0x18: ec.SECP384R1(), 0x19: ec.SECP521R1()}
point = lambda key: key.public_bytes(Encoding.X962, PublicFormat.UncompressedPoint)

def public(key, rsae=True):
    """The words for a public key."""
    if isinstance(key, rsa.RSAPublicKey):
        return b(rsae), x(number(key.public_numbers().n)), x(number(key.public_numbers().e))
    if isinstance(key, ec.EllipticCurvePublicKey):
        return next(c for c, E in CURVES.items() if E.name == key.curve.name), x(point(key))
    return 25519 if isinstance(key, ed25519.Ed25519PublicKey) else 448, x(key.public_bytes_raw())

def covered(server, content):
    return b" " * 64 + b"TLS 1.3, " + (b"server" if server else b"client") + b" CertificateVerify\0" + content

TERMS = ["early", "ext binder", "res binder", "c e traffic", "e exp master", "c e traffic 2", "e exp master 2", "handshake",
         "c hs traffic", "s hs traffic", "master", "c ap traffic", "s ap traffic", "exp master", "res master"]

def secrets_line(H, connection, known):
    """The line for the secrets in known, which are given in hexadecimal."""
    return " ".join([f"secrets-{H}", "b" + "".join(str(int(t in known)) for t in TERMS), *connection, "=>",
                     *("x" + known[t] for t in TERMS if t in known)])

def through(H, places, last):
    """The string that is hashed for the first places of a handshake."""
    first = places[0]
    if last > 0 and places[1] is not None and first is not None:
        first = b"\xfe\0\0" + bytes([size(H)]) + digest(H, first)
    return b"".join(m for m in [first] + places[1:last + 1] if m is not None)
