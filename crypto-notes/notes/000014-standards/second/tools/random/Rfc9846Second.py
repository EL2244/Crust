#!/usr/bin/env python3
"""Rfc9846Second.py SEED COUNT: random inputs (Python's Mersenne Twister), with results from hashlib and the package
cryptography, and handshakes between two ends of the module ssl, whose secrets come from its key log."""
import datetime, os, random, sys, tempfile
from tls_second import *
from cryptography import x509
from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric import padding, x448, x25519
from cryptography.hazmat.primitives.asymmetric.utils import encode_dss_signature
rng = random.Random(int(sys.argv[1]))
some = lambda n: rng.randbytes(rng.randrange(n))
maybe = lambda v: v if rng.randrange(3) else None

def sample(T):
    """A string that is mostly of type T."""
    if isinstance(T, (int, list)):
        return rng.randbytes(T) if isinstance(T, int) else b"".join(map(sample, T))
    if T[0] == "const":
        return (T[2] + (rng.randrange(12) == 0)).to_bytes(T[1])
    if T[0] in ("block", "array"):
        return rng.randbytes(T[1])
    if T[0] == "string":
        s = rng.randbytes(rng.randrange(max(T[1] - 1, 0), min(T[1] + 40, T[2] + 2)))
    else:
        s = b"".join(sample(T[3]) for _ in range(rng.randrange(4)))
    w = len(number(T[2]))
    return (len(s) % 256 ** w).to_bytes(w) + s

def schedule(H, psk, shared, places):
    zero, derive = bytes(size(H)), lambda s, l, last: expand(
        H, s, l, digest(H, b"" if last is None else through(H, places, last)), size(H))
    early = mac(H, zero, zero if psk is None else psk)
    handshake = mac(H, derive(early, b"derived", None), zero if shared is None else shared)
    main = mac(H, derive(handshake, b"derived", None), zero)
    s = {"early": early, "handshake": handshake, "master": main}
    for secret, label, last in (
            (early, "ext binder", None), (early, "res binder", None), (early, "c e traffic", 0), (early, "e exp master", 0),
            (handshake, "c hs traffic", 3), (handshake, "s hs traffic", 3), (main, "c ap traffic", 8),
            (main, "s ap traffic", 8), (main, "exp master", 8), (main, "res master", 12)):
        s[label] = derive(secret, label.encode(), last)
    return s | {"c e traffic 2": derive(early, b"c e traffic", 2), "e exp master 2": derive(early, b"e exp master", 2)}

finished = lambda H, base, h: mac(H, expand(H, base, b"finished", b"", size(H)), h)
def update(H, s, n):
    for _ in range(n):
        s = expand(H, s, b"traffic upd", b"", size(H))
    return s

for _ in range(int(sys.argv[2])):
    s = some(9)
    out("value", x(s), "=>", int.from_bytes(s))
    n, v = rng.randrange(5), rng.randrange(2 ** 40)
    out("digits", n, v, "=>", x((v % 256 ** n).to_bytes(n)))
    v = 2 ** rng.randrange(1, 70) - rng.randrange(2)
    out("width", v, "=>", len(number(v)))
    for op, T in [*TYPES.items(), *((f"body 32 {k}", T) for k, T in BODIES.items()),
                  *(("extension %d %d" % k, T) for k, T in EXTENSIONS.items())]:
        s = sample(T)
        both(op, T, rng.choice([s, s, s, s[:-1], s + b"\0"]))

    H = rng.choice(list(HASH))
    L = size(H)
    psk, shared, places = maybe(some(70)), maybe(some(70)), [maybe(some(50)) for _ in range(13)]
    connection, secrets = [x(psk), x(shared), *map(x, places)], schedule(H, psk, shared, places)
    out(secrets_line(H, connection, {name: secret.hex() for name, secret in secrets.items()}))
    server, N, last = rng.randrange(2), rng.randrange(4), rng.randrange(13)
    base = update(H, secrets["cs"[server] + " ap traffic"], N)
    out(f"generation-{H}", b(server), N, *connection, "=>", x(base))
    out(f"through-{H}", last, *map(x, places), "=>", x(through(H, places, last)))
    certificate, verify, request = maybe(some(50)), maybe(some(50)), some(30)
    for mode, key, context in ((0, secrets["s hs traffic"], through(H, places, 5)),
                               (1, secrets["c hs traffic"], through(H, places, 9)),
                               (f"2 {b(server)} {x(request)} {N}", base, through(H, places, 12) + request)):
        out(f"verifyData-{H}", mode, x(certificate), x(verify), *connection, "=>",
            x(finished(H, key, digest(H, context + (certificate or b"") + (verify or b"")))))
    secret, label, context, n = rng.randbytes(L), rng.randbytes(rng.randrange(1, 250)), some(256), rng.randrange(300)
    out(f"ExpandLabel-{H}", x(secret), x(label), x(context), n, "=>", x(expand(H, secret, label, context, n)))
    out(f"DeriveSecret-{H}", x(secret), x(label), x(context), "=>", x(expand(H, secret, label, digest(H, context), L)))
    out(f"nextSecret-{H}", x(secret), "=>", x(update(H, secret, 1)))
    out(f"ticketPSK-{H}", x(secret), x(context), "=>", x(expand(H, secret, b"resumption", context, L)))
    given = maybe(context)
    out(f"Exporter-{H}", x(secret), x(label), x(given), n, "=>", x(expand(
        H, expand(H, secret, label, digest(H, b""), L), b"exporter", digest(H, given or b""), n)))
    counted = lambda w, s: len(s).to_bytes(w) + s
    binders = counted(2, b"".join(counted(1, rng.randbytes(rng.choice([32, 48]))) for _ in range(rng.randrange(1, 4))))
    offered = counted(2, counted(2, label) + rng.randbytes(4)) + binders
    hello = b"\1" + counted(3, b"\3\3" + rng.randbytes(32) + b"\0\0\2\x13\1\1\0" +
                            counted(2, b"\0\x2b\0\3\2\3\4\0\x29" + counted(2, offered)))
    short, external, psk = hello[:-len(binders)], rng.randrange(2), some(70)
    key = schedule(H, psk, None, places)["ext binder" if external else "res binder"]
    out("Truncate", x(hello), "=>", x(short))
    out(f"binder-{H}", x(psk), b(external), x(hello), "=>", x(finished(H, key, digest(H, short))))
    messages = through("SHA-256", [request, context], 1) + short
    out(f"binder-{H}", x(psk), b(external), x(hello), x(request), x(context), "=>",
        x(finished(H, key, digest(H, messages))), x(finished(H, key, digest("SHA-256", messages))))
    age, add = rng.randrange(2 ** 30), rng.randrange(2 ** 32)
    out("obfuscatedAge", age, add, "=>", (age + add) % 2 ** 32)
    out("recoveredAge", (age + add) % 2 ** 32, add, "=>", age)
    out("expectedArrivalTime", 2 ** 40, 17, (age + add) % 2 ** 32, add, "=>", 2 ** 40 + 17 + age)
    random32 = rng.randbytes(32)
    out("marked", x(random32), b(server), "=>", x(random32[:24] + b"DOWNGRD" + bytes([server])))
    out("checkDowngrade", x(random32), "=>")

    suite = rng.choice(list(SUITES))
    H, n, AEAD = SUITES[suite]
    secret = rng.randbytes(size(H))
    key, iv = expand(H, secret, b"key", b"", n), expand(H, secret, b"iv", b"", 12)
    out("trafficKeys", x(suite), x(secret), "=>", x(key), x(iv))
    sequence, kind, content, zeros = rng.randrange(2 ** 64), rng.choice([21, 22, 23]), some(80) + b"\0", rng.randrange(40)
    out("nonce", x(iv), sequence, "=>", x(nonce(iv, sequence)))
    def sealed(inner, version=b"\3\3"):
        header = b"\x17" + version + (len(inner) + (8 if suite[1] == 5 else 16)).to_bytes(2)
        return header + AEAD(key).encrypt(nonce(iv, sequence), inner, header)
    words = x(suite), x(key), x(iv), sequence
    inner = content + bytes([kind]) + bytes(zeros)
    record = sealed(inner)
    out("unpadded", x(inner), "=>", kind, x(content))
    out("protect", *words, kind, x(content), zeros, len(inner), "=>", x(record))
    out("protect", *words, kind, x(content), zeros, len(inner) - 1, "=> fail")
    for version in range(2):
        opened = lambda r, limit, *result, whole=1: out("deprotect", b(version), b(whole), *words, x(r), limit, "=>", *result)
        opened(record, len(inner), kind, x(content))
        opened(record, len(inner) - 1, "fail 22")
        opened(record, len(content) + 1, kind, x(content), whole=0)
        opened(record, len(content), "fail 22", whole=0)
        opened(record[:-1] + bytes([record[-1] ^ 1]), 16385, "fail 20")
        opened(sealed(inner, b"\3\1"), 16385, *[(kind, x(content)), ["fail 50"]][version])
        opened(b"\x17\3\1" + record[3:], 16385, ["fail 20", "fail 50"][version])
        opened(b"\x16" + record[1:], 16385, "fail 10")
        opened(sealed(bytes(zeros)), 16385, "fail 10")
        opened(sealed(bytes(zeros + 2)), zeros + 1, "fail 10 22")
        opened(sealed(bytes([kind]) + bytes(zeros)), 16385, *([23, "x"] if kind == 23 else ["fail 10"]))
        opened(sealed(content + bytes([rng.choice([20, 24])])), 16385, "fail 10")

    code = rng.choice(list(CURVES))
    d, e = (rng.randrange(1, 2 ** (CURVES[code].key_size - 1)) for _ in range(2))
    u, v = (ec.derive_private_key(k, CURVES[code]) for k in (d, e))
    out("share", code, x(number(d)), "=>", x(point(u.public_key())))
    out("receive b1", code, x(number(d)), x(point(v.public_key())), "=>", x(u.exchange(ec.ECDH(), v.public_key())))
    out("receive b1", code, x(number(d)), x(b"\5" + point(v.public_key())[1:]), "=> fail 47")
    code, n, Key = rng.choice([(0x1D, 32, x25519.X25519PrivateKey), (0x1E, 56, x448.X448PrivateKey)])
    d, e = rng.randbytes(n), rng.randbytes(n)
    u, v = Key.from_private_bytes(d), Key.from_private_bytes(e).public_key()
    out("share", code, x(d), "=>", x(u.public_key().public_bytes_raw()))
    out("receive b1", code, x(d), x(v.public_bytes_raw()), "=>", x(u.exchange(v)))
    p = rng.choice([23, 251, 65543, 2 ** 89 - 1])
    w, e, Y = len(number(p)), rng.randrange(p), rng.randrange(p + 2)
    Z = pow(Y, e, p)
    for checked in 0, 1:
        out("finiteField", b(checked), p, e, x(Y.to_bytes(w)), "=>",
            x(Z.to_bytes(w)) if 1 < Y < p - 1 and (not checked or 1 < Z < p - 1) else "fail 47")

KEYS = [lambda: rsa.generate_private_key(65537, 2048), ed25519.Ed25519PrivateKey.generate, ed448.Ed448PrivateKey.generate,
        *(lambda E=E: ec.generate_private_key(E) for E in CURVES.values())]
for key in (make() for make in KEYS[1:3]):
    M = some(200)
    code, body = (0x0807 if len(key.sign(M)) == 64 else 0x0808), key.sign(M)
    body = code.to_bytes(2) + len(body).to_bytes(2) + body
    out("certificateVerify", code, x(M), public(key.public_key())[0], x(key.private_bytes_raw()), "=>",
        x(b"\x0f" + len(body).to_bytes(3) + body))
for code, E in CURVES.items():
    algorithm, n = {0x17: hashes.SHA256(), 0x18: hashes.SHA384(), 0x19: hashes.SHA512()}[code], E.group_order
    M, d, k = some(200), rng.randrange(1, n), rng.randrange(1, n)
    r = ec.derive_private_key(k, E).public_key().public_numbers().x % n
    body = encode_dss_signature(r, pow(k, -1, n) * (int.from_bytes(hashlib.new(algorithm.name, M).digest()) + r * d) % n)
    ec.derive_private_key(d, E).public_key().verify(body, M, ec.ECDSA(algorithm))
    body = bytes([code - 0x13, 3]) + len(body).to_bytes(2) + body
    out("certificateVerify", int.from_bytes(body[:2]), x(M), code, x(number(d)), x(number(k)), "=>",
        x(b"\x0f" + len(body).to_bytes(3) + body))
# Records at the limits.
key, iv, content = rng.randbytes(32), rng.randbytes(12), rng.randbytes(2 ** 14)
seal = lambda inner: (h := b"\x17\3\3" + (len(inner) + 16).to_bytes(2)) + ChaCha20Poly1305(key).encrypt(iv, inner, h)
out("protect x1303", x(key), x(iv), 0, 23, x(content), 0, 16385, "=>", x(seal(content + b"\x17")))
out("protect x1303", x(key), x(iv), 0, 23, x(content), 1, 16386, "=> fail")
for whole, extra, result in (1, b"\x17", None), (1, b"\x17\0", 22), (0, b"\x17\0", None), (0, b"\0\x17", 22), \
                            (0, b"\x17" + bytes(239), None), (0, b"\x17" + bytes(240), 22):
    out("deprotect b0", b(whole), "x1303", x(key), x(iv), 0, x(seal(content + extra)), 20000, "=>",
        *(["fail", result] if result else [23, x(content)]))
out("plainRecord 22", x(content), "b0 =>", x(b"\x16\3\3\x40\0" + content))
out("plainRecord 22", x(content + b"\0"), "b0 => fail")
out("receivePlain", x(b"\x16\3\3\x40\0" + content), "=> 22", x(content))
out("receivePlain", x(b"\x16\3\3\x40\1" + content + b"\0"), "=> fail 22")
key = KEYS[0]()
for code, algorithm in (0x0809, hashes.SHA256()), (0x080a, hashes.SHA384()), (0x080b, hashes.SHA512()):
    M = some(200)
    body = key.sign(M, padding.PSS(padding.MGF1(algorithm), algorithm.digest_size), algorithm)
    message = b"\x0f\0\1\4" + code.to_bytes(2) + b"\1\0" + body
    for rsae, result in (0, ""), (1, "fail 47 51 fail 47 51"):
        out("checkCertificateVerify", x(b"\0\2" + code.to_bytes(2)), x(M), x(message), *public(key.public_key(), rsae),
            "=>", result)

# The suite is set in OpenSSL's configuration, which is read once.
folder = tempfile.TemporaryDirectory()
path = lambda name: os.path.join(folder.name, name)
names = ["AES_128_GCM_SHA256", "AES_256_GCM_SHA384", "CHACHA20_POLY1305_SHA256", "AES_128_CCM_SHA256"]
open(path("cnf"), "w").write("openssl_conf = a\n[a]\nssl_conf = b\n[b]\nsystem_default = c\n[c]\n"
                             f"Ciphersuites = TLS_{rng.choice(names)}\n")
os.environ["OPENSSL_CONF"] = path("cnf")
import ssl

def records(stream):
    while stream:
        n = 5 + int.from_bytes(stream[3:5])
        yield stream[:n]
        stream = stream[n:]

for make in KEYS:
    key, name, now = make(), x509.Name.from_rfc4514_string("CN=a"), datetime.datetime.now()
    certificate = x509.CertificateBuilder(name, name, key.public_key(), 1, now, now + datetime.timedelta(1)).sign(
        key, hashes.SHA256() if hasattr(key, "key_size") else None)
    open(path("pem"), "wb").write(certificate.public_bytes(Encoding.PEM) + key.private_bytes(
        Encoding.PEM, serialization.PrivateFormat.PKCS8, serialization.NoEncryption()))
    client, server = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT), ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    client.check_hostname, client.verify_mode, client.keylog_filename = False, ssl.CERT_NONE, path("log")
    server.load_cert_chain(path("pem"))
    pipes = [ssl.MemoryBIO() for _ in range(4)]
    ends = client.wrap_bio(pipes[0], pipes[1]), server.wrap_bio(pipes[2], pipes[3], server_side=True)
    sent = [b"", b""]
    for i in 0, 1, 0, 1:
        try:
            ends[i].do_handshake()
            ends[i].write(some(100) + b"a")
        except ssl.SSLWantReadError:
            pass
        data = pipes[2 * i + 1].read()
        sent[i] += data
        pipes[2 - 2 * i].write(data)
    log = {w[0]: bytes.fromhex(w[2]) for w in map(str.split, open(path("log"))) if w[0] != "#"}
    hello = [next(records(s))[5:] for s in sent]
    suite = hello[1][39 + hello[1][38]:][:2]
    H, n, AEAD = SUITES[suite]
    transcript = hello[0] + hello[1]
    offered = next(bytes.fromhex(w[1:]) for w, t in zip(*[reversed(parse(BODIES[1], hello[0][4:]))] * 2) if t == 13)
    for i, role in (1, "SERVER"), (0, "CLIENT"):
        both(f"body 32 {i + 1}", BODIES[i + 1], hello[i][4:])
        secret, sequence, done = log[role + "_HANDSHAKE_TRAFFIC_SECRET"], 0, False
        for record in records(sent[i]):
            if record[0] != 23:
                out("receivePlain", x(record), "=>", record[0], x(record[5:]))
                continue
            k, iv = expand(H, secret, b"key", b"", n), expand(H, secret, b"iv", b"", 12)
            inner = AEAD(k).decrypt(nonce(iv, sequence), record[5:], record[:5])
            out("trafficKeys", x(suite), x(secret), "=>", x(k), x(iv))
            out("protect", x(suite), x(k), x(iv), sequence, inner[-1], x(inner[:-1]), 0, 16385, "=>", x(record))
            sequence += 1
            if done:
                continue
            if inner[0] == 15:
                out("checkCertificateVerify", x(offered), x(covered(True, digest(H, transcript))), x(inner[:-1]),
                    *public(key.public_key()), "=>")
            if inner[0] == 20:
                out(f"mac-{H}", x(secret), x(transcript), "=>", x(inner[4:-1]))
                secret, sequence, done = log[role + "_TRAFFIC_SECRET_0"], 0, True
            transcript += inner[:-1]
