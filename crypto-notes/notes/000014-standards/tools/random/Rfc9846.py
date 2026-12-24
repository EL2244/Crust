#!/usr/bin/env python3
"""Rfc9846.py SEED COUNT: handshakes with the TLS server of Python's ssl module, which is OpenSSL's. The client is
written here, so that its keys are known. A result is a secret that the server logs, a message or record that it
sends, or one that it accepts."""
import atexit, os, shutil, subprocess, sys

# The configuration is read when the library is first loaded.
folder = subprocess.check_output(["mktemp", "-d"], text=True).strip()
atexit.register(shutil.rmtree, folder)
version = subprocess.check_output([sys.executable, "-c", "import ssl; print(ssl.OPENSSL_VERSION_NUMBER)"])
HYBRID = int(version) >= 0x30500000
open(f"{folder}/conf", "w").write("openssl_conf = a\n[a]\nssl_conf = b\n[b]\nsystem_default = c\n[c]\n"
    "Ciphersuites = TLS_AES_128_GCM_SHA256:TLS_AES_256_GCM_SHA384:"
    "TLS_CHACHA20_POLY1305_SHA256:TLS_AES_128_CCM_SHA256:TLS_AES_128_CCM_8_SHA256\nGroups = P-256:P-384:P-521:X25519:X448:"
    "ffdhe2048:ffdhe3072:ffdhe4096:ffdhe6144:ffdhe8192" + ":X25519MLKEM768:SecP256r1MLKEM768:SecP384r1MLKEM1024" * HYBRID + "\n")
os.environ["OPENSSL_CONF"] = f"{folder}/conf"
import base64, hashlib, hmac, random, ssl
from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, ed448, ed25519, padding, rsa, utils, x448, x25519
from cryptography.hazmat.primitives.ciphers.aead import AESCCM, AESGCM, ChaCha20Poly1305

rng = random.Random(int(sys.argv[1]))
x = lambda s: "fail" if s is None else "x" + s.hex()
xs = lambda l: " ".join(map(x, l))
u = lambda n, v: v.to_bytes(n)
vec = lambda n, s: u(n, len(s)) + s
ext = lambda t, s: u(2, t) + vec(2, s)
message = lambda t, s: u(1, t) + vec(3, s)
flip = lambda s, start=0: (int.from_bytes(s) ^ 1 << rng.randrange(8 * (len(s) - start))).to_bytes(len(s))
SUITES = {0x1301: (AESGCM, 16, "256"), 0x1302: (AESGCM, 32, "384"), 0x1303: (ChaCha20Poly1305, 32, "256"),
          0x1304: (AESCCM, 16, "256"), 0x1305: (lambda k: AESCCM(k, 8), 16, "256")}
CURVES = {0x17: ec.SECP256R1(), 0x18: ec.SECP384R1(), 0x19: ec.SECP521R1()}
SCHEMES = {0x403: "P-256", 0x503: "P-384", 0x603: "P-521", 0x804: "rsa:1280", 0x805: "rsa:1280", 0x806: "rsa:1280",
           0x807: "ed25519", 0x808: "ed448", 0x809: "rsa-pss:1280", 0x80a: "rsa-pss:1280", 0x80b: "rsa-pss:1280"}
DIGESTS = {0x403: 256, 0x503: 384, 0x603: 512, 0x804: 256, 0x805: 384, 0x806: 512, 0x809: 256, 0x80a: 384, 0x80b: 512}
PLACES = "CH1 HRR CH2 SH EE CR sC sCV sF EOED cC cCV cF".split()

def openssl(*args):
    return subprocess.check_output(["openssl", *args], stderr=subprocess.DEVNULL, env={"PATH": os.environ["PATH"]})

def identity(kind):
    """The file with a key and its certificate, the key, and both keys as arguments."""
    path = f"{folder}/{kind}"
    if not os.path.exists(path):
        spec = ["ec", "-pkeyopt", f"ec_paramgen_curve:{kind}"] if kind[0] == "P" else [kind]
        open(path, "wb").write(openssl("req", "-x509", "-nodes", "-subj", "/CN=x", "-keyout", "-", "-newkey", *spec))
    pem = open(path, "rb").read()
    key, der = serialization.load_pem_private_key(pem, None), x509.load_pem_x509_certificate(pem).public_bytes(serialization.Encoding.DER)
    if kind[0] == "e":
        return path, der, key, x(key.private_bytes_raw()), x(key.public_key().public_bytes_raw())
    n, p = key.private_numbers(), key.private_numbers().public_numbers
    return (path, der, key) + ((n.private_value, f"{p.x} {p.y}") if kind[0] == "P" else (f"{p.n} {n.d}", f"{p.n} {p.e}"))

def sign(scheme, key, m):
    h = getattr(hashes, f"SHA{DIGESTS.get(scheme, 256)}")()
    return key.sign(m, *{"P": [ec.ECDSA(h)], "r": [padding.PSS(padding.MGF1(h), h.digest_size), h], "e": []}[SCHEMES[scheme][0]])

def randomness(scheme, key, m, signature):
    """The salt or the secret number that gives this signature."""
    if SCHEMES[scheme][0] == "e":
        return "fail"
    H = getattr(hashlib, f"sha{DIGESTS[scheme]}")
    if SCHEMES[scheme][0] == "P":
        (r, s), n = utils.decode_dss_signature(signature), key.curve.group_order
        return pow(s, -1, n) * (int.from_bytes(H(m).digest()) + r * key.private_numbers().private_value) % n
    p, L = key.public_key().public_numbers(), H().digest_size
    em = pow(int.from_bytes(signature), p.e, p.n).to_bytes(len(signature))
    mask = b"".join(H(em[-L - 1:-1] + u(4, i)).digest() for i in range(9))
    return x(bytes(a ^ b for a, b in zip(em[:-L - 1], mask))[-L:])

def prime(n):
    pem = openssl("genpkey", "-genparam", "-algorithm", "DH", "-pkeyopt", f"group:ffdhe{8 * n}")
    return int.from_bytes(base64.b64decode(pem.split(b"-----")[2])[9:9 + n])

def key_pair(group):
    """The private key in bytes, the share, and the function from the share of the peer to the secret."""
    if group in CURVES:
        curve = CURVES[group]
        k = ec.derive_private_key(d := rng.randrange(1, curve.group_order), curve)
        share = k.public_key().public_bytes(serialization.Encoding.X962, serialization.PublicFormat.UncompressedPoint)
        return u(len(share) // 2, d), share, lambda s: k.exchange(ec.ECDH(), ec.EllipticCurvePublicKey.from_encoded_point(curve, s))
    if group in (0x1d, 0x1e):
        private, public, n = (x25519.X25519PrivateKey, x25519.X25519PublicKey, 32) if group == 0x1d else \
                             (x448.X448PrivateKey, x448.X448PublicKey, 56)
        k = private.from_private_bytes(d := rng.randbytes(n))
        return d, k.public_key().public_bytes_raw(), lambda s: k.exchange(public.from_public_bytes(s))
    n = [256, 384, 512, 768, 1024][group - 0x100]
    p, d = prime(n), rng.getrandbits(400) + 1
    return u(51, d), u(n, pow(2, d, p)), lambda s: u(n, pow(int.from_bytes(s), d, p))

def parse_extensions(s):
    while s:
        n = int.from_bytes(s[2:4])
        yield int.from_bytes(s[:2]), s[4:4 + n]
        s = s[4 + n:]

class Connection:
    def __init__(self, context, suite):
        self.context, self.suite, (self.aead, self.key_length, self.bits) = context, suite, SUITES[suite]
        self.H, self.name = getattr(hashlib, "sha" + self.bits), "SHA-" + self.bits
        self.L = self.H().digest_size
        self.i, self.o = ssl.MemoryBIO(), ssl.MemoryBIO()
        self.server, self.M = context.wrap_bio(self.i, self.o, server_side=True), {}

    def expand(self, secret, label, context, n):
        info, T, t = u(2, n) + vec(1, b"tls13 " + label) + vec(1, context), b"", b""
        while len(T) < n:
            T += (t := hmac.digest(secret, t + info + u(1, len(T) // self.L + 1), self.H))
        return T[:n]

    def messages(self, last):
        return [self.M[p] for p in PLACES[:PLACES.index(last) + 1] if p in self.M]

    def hash(self, M):
        if "HRR" in self.M:
            M = [message(254, self.H(M[0]).digest())] + M[1:]
        return self.H(b"".join(M)).digest()

    def derive(self, secret, label, last=None):
        return self.expand(secret, label, self.hash(self.messages(last)) if last else self.H().digest(), self.L)

    def finished(self, base, M):
        return hmac.digest(self.expand(base, b"finished", b"", self.L), self.hash(M), self.H)

    def keys(self, secret):
        k, iv = self.expand(secret, b"key", b"", self.key_length), self.expand(secret, b"iv", b"", 12)
        print(f"write-keys {self.suite} {x(secret)} => {x(k)} {x(iv)}")
        return [k, iv, 0]

    def log(self, name):
        lines = [l.split() for l in open(self.context.keylog_filename)]
        return next(bytes.fromhex(l[2]) for l in lines if l[:2] == [name, self.random.hex()])

    def send(self, kind, fragment, pad=0):
        k, iv, n = self.write
        inner = fragment + u(1, kind) + bytes(pad)
        header = b"\x17\3\3" + u(2, len(inner) + (8 if self.suite == 0x1305 else 16))
        record = header + self.aead(k).encrypt(u(12, int.from_bytes(iv) ^ n), inner, header)
        print(f"protect {self.suite} {x(k)} {x(iv)} {n} {kind} {x(fragment)} {pad} => {x(record)}")
        self.write[2] += 1
        self.i.write(record)

    def step(self, f, *args):
        try:
            return f(*args)
        except ssl.SSLWantReadError:
            pass

    def receive(self):
        """The handshake messages and other fragments that the server has sent. The keys can change between them."""
        data, rest = self.o.read(), b""
        while data:
            n = 5 + int.from_bytes(data[3:5])
            record, data = data[:n], data[n:]
            kind, fragment = record[0], record[5:]
            if kind == 23:
                k, iv, i = self.read
                inner = self.aead(k).decrypt(u(12, int.from_bytes(iv) ^ i), fragment, record[:5]).rstrip(b"\0")
                kind, fragment, keys = inner[-1], inner[:-1], f"{self.suite} {x(k)} {x(iv)}"
                print(f"deprotect {keys} {i} {x(record)} => {kind} 771 {x(fragment)}")
                if len(record) < 100:
                    print(f"deprotect {keys} {i + 1} {x(record)} => fail\ndeprotect {keys} {i} {x(flip(record))} => fail")
                self.read[2] += 1
            if kind != 22:
                yield from [fragment] * (kind != 20)
                continue
            rest += fragment
            while len(rest) >= 4 and len(rest) >= (n := 4 + int.from_bytes(rest[1:4])):
                yield rest[:n]
                rest = rest[n:]

    def authenticate(self, context, request, scheme, base):
        """The Certificate, CertificateVerify and Finished messages of the client."""
        _, der, key, _, public = identity(SCHEMES[scheme])
        c = message(11, vec(1, request[5:5 + request[4]]) + vec(3, vec(3, der) + vec(2, b"")))
        covered = b" " * 64 + b"TLS 1.3, client CertificateVerify\0" + self.hash(context + [c])
        v = message(15, u(2, scheme) + vec(2, sign(scheme, key, covered)))
        print(f"CertificateVerify-verify-{self.name} {scheme} 0 {x(v)} {len(context) + 1} {xs(context + [c])} {public} => b1")
        return c, v, message(20, self.finished(base, context + [c, v]))

    def hello(self, group, share, scheme, psk):
        body = ext(43, b"\2\3\4") + ext(10, vec(2, u(2, group))) + ext(13, vec(2, u(2, scheme))) + ext(49, b"") + \
            ext(45, vec(1, b"\0" if share is None else b"\1"))
        if share is not None:
            body += ext(51, vec(2, share and u(2, group) + vec(2, share)))
        if psk:
            body += ext(41, vec(2, vec(2, psk[1]) + u(4, psk[2])) + vec(2, vec(1, bytes(self.L))))
        hello = message(1, b"\3\3" + self.random + b"\0" + vec(2, u(2, self.suite)) + b"\1\0" + vec(2, body))
        if psk:
            truncated, earlier = hello[:-self.L - 3], self.messages("HRR")
            key = self.derive(hmac.digest(bytes(self.L), psk[0], self.H), psk[3])
            hello = truncated + vec(2, vec(1, binder := self.finished(key, earlier + [truncated])))
            print(f"binder {self.suite} {self.suite} {x(key)} {x(hello)} {xs(earlier)} => {x(binder)}")
            print(f"valid-binder {self.suite} {x(key)} 0 {x(hello)} {xs(earlier)} => b1")
            print(f"valid-binder {self.suite} {x(key)} 0 {x(flip(hello, len(hello) - self.L))} {xs(earlier)} => b0")
            print(f"OfferedPsks {x(hello)} => {x(psk[1])} {psk[2]} {x(binder)}")
            mask = "b01" if psk[3] == b"ext binder" else "b001"
            print(f"schedule-{self.name} {mask} {x(psk[0])} {'fail ' * 14}=> {x(key)}")
        self.M["CH2" if "HRR" in self.M else "CH1"] = hello
        self.i.write(b"\x16\3\3" + vec(2, hello))
        self.step(self.server.do_handshake)
        return self.receive()

    def handshake(self, group, pair, scheme, retry=False, psk=None, client=None):
        """pair is what key_pair gives, or None for a handshake with the PSK alone."""
        self.random, (private, share, exchange), M = rng.randbytes(32), pair or (None, None, None), self.M
        if retry:
            M["HRR"] = next(self.hello(group, b"", scheme, psk))
            print(f"Transcript-Hash-{self.name} {xs(M.values())} => {x(message(254, self.H(M['CH1']).digest()) + M['HRR'])}",
                  x(self.hash(self.messages("HRR"))))
        flight = self.hello(group, share, scheme, psk)
        M["SH"] = next(flight)
        extensions = dict(parse_extensions(M["SH"][44:]))
        assert not psk or 41 in extensions
        chs, shs = self.log("CLIENT_HANDSHAKE_TRAFFIC_SECRET"), self.log("SERVER_HANDSHAKE_TRAFFIC_SECRET")
        self.read, self.write = self.keys(shs), self.keys(chs)
        for m in flight:
            M[{8: "EE", 13: "CR", 11: "sC", 15: "sCV", 20: "sF"}[m[0]]] = m
        if "sCV" in M:
            _, _, key, secret, public = identity(SCHEMES[scheme])
            context, v = f"{len(self.messages('sC'))} {xs(self.messages('sC'))}", M["sCV"]
            r = randomness(scheme, key, b" " * 64 + b"TLS 1.3, server CertificateVerify\0" + self.hash(self.messages("sC")), v[8:])
            print(f"CertificateVerify-sign-{self.name} {scheme} 1 {r} {context} {secret} => {x(v)}")
            print(f"CertificateVerify-verify-{self.name} {scheme} 1 {x(v)} {context} {public} => b1")
            print(f"CertificateVerify-verify-{self.name} {scheme} 1 {x(flip(v, len(v) - 20))} {context} {public} => b0")
        arguments = f"{x(M.get('sC'))} {x(M.get('sCV'))} {xs(self.messages('CR'))}"
        for m, result in (M["sF"], 1), (flip(M["sF"]), 0), (M["sF"] + b"\0", 0):
            print(f"Finished-verify-{self.name} {x(shs)} {x(m)} {arguments} => b{result}")
        if "CR" in M:
            M["cC"], M["cCV"], M["cF"] = self.authenticate(self.messages("sF"), M["CR"], client, chs)
        else:
            M["cF"] = message(20, self.finished(chs, self.messages("sF")))
        self.send(22, b"".join(M[p] for p in PLACES[10:] if p in M), rng.choice([0, 1, 40]))
        self.server.do_handshake()
        self.cap, self.sap = self.log("CLIENT_TRAFFIC_SECRET_0"), self.log("SERVER_TRAFFIC_SECRET_0")
        self.logged = logged = [chs, shs, self.cap, self.sap, self.log("EXPORTER_SECRET")]
        extract = lambda salt, ikm: hmac.digest(salt, ikm or bytes(self.L), self.H)
        self.shared = shared = pair and exchange(extensions[51][4:])
        main = extract(self.derive(extract(self.derive(extract(bytes(self.L), psk and psk[0]), b"derived"), shared), b"derived"), None)
        self.resumption = self.derive(main, b"res master", "cF")
        arguments = f"b000000110111011 {x(psk and psk[0])} {x(private)} {xs(map(M.get, PLACES))} => {xs(logged)} {x(M['sF'])} {x(M['cF'])}"
        if group < 0x200:
            print(f"client {self.suite} {arguments}" if pair else f"schedule-{self.name} {arguments}")
        if pair and group < 0x200:
            print(f"key-share {group} {x(private)} => {x(u(2, group) + vec(2, share))}")
            print(f"shared-secret {group} {x(private)} {x(extensions[51][4:])} => {x(shared)}")
        self.read, self.write = self.keys(self.sap), self.keys(self.cap)
        self.tickets = list(self.receive())

    def exchange(self):
        data = rng.randbytes(rng.randrange(1, 80))
        self.send(23, data, rng.choice([0, 1, rng.randrange(300)]))
        assert self.server.read() == data
        self.server.write(data)

    def update(self, N):
        """Both sides go from generation N - 1 to N."""
        following = lambda s, n: following(self.expand(s, b"traffic upd", b"", self.L), n - 1) if n else s
        c, s, early = following(self.cap, N), following(self.sap, N), rng.randbytes(self.L)
        self.send(22, message(24, b"\1"))
        self.write = self.keys(c)
        self.exchange()
        records = self.receive()
        assert next(records) == message(24, b"\0")
        self.read = self.keys(s)
        next(records)
        print(f"traffic-secrets-{self.name} {N} {xs([early] + self.logged[:4])} => {xs([early] + self.logged[:2] + [c, s, c])}")
        return c

    def psk(self):
        """The PSK, identity, obfuscated age and label for the last ticket."""
        t = self.tickets[-1][4:]
        nonce, rest = t[9:9 + t[8]], t[9 + t[8]:]
        ticket = rest[2:2 + int.from_bytes(rest[:2])]
        print(f"NewSessionTicket {x(t)} => {int.from_bytes(t[:4])} {int.from_bytes(t[4:8])} {x(nonce)} {x(ticket)}")
        key = self.expand(self.resumption, b"resumption", nonce, self.L)
        print(f"ticket-PSK-{self.name} {x(self.resumption)} {x(nonce)} => {x(key)}")
        return key, ticket, int.from_bytes(t[4:8]), b"res binder"

def server(scheme, client=None, later=False):
    context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    context.set_ciphers("DEFAULT@SECLEVEL=0")
    context.load_cert_chain(identity(SCHEMES[scheme])[0])
    context.keylog_filename = f"{folder}/log"
    context.options |= 0x400  # SSL_OP_ALLOW_NO_DHE_KEX
    if client:
        context.load_verify_locations(identity(SCHEMES[client])[0])
        context.verify_mode, context.post_handshake_auth = ssl.CERT_REQUIRED, later
    return context

def certificates_only(i):
    """The schemes that are not defined for handshake messages, and signatures and shares that are refused."""
    scheme, h = [(0x401, hashes.SHA256()), (0x501, hashes.SHA384()), (0x601, hashes.SHA512()), (0x201, hashes.SHA1()),
                 (0x203, hashes.SHA1())][i % 5]
    _, _, key, secret, public = identity("P-256" if scheme == 0x203 else "rsa:1280")
    m = b" " * 64 + b"TLS 1.3, server CertificateVerify\0" + hashlib.sha256(b"a").digest()
    s = key.sign(m, ec.ECDSA(h)) if scheme == 0x203 else key.sign(m, padding.PKCS1v15(), h)
    k = 0
    if scheme == 0x203:
        (a, b), n = utils.decode_dss_signature(s), key.curve.group_order
        k = pow(b, -1, n) * (int.from_bytes(hashlib.sha1(m).digest()) + a * secret) % n
    print(f"sign {scheme} {k} {x(m)} {secret} => {x(s)}\nverify {scheme} {x(m)} {x(s)} {public} => b01")
    print(f"verify {scheme} {x(flip(m))} {x(s)} {public} => b00")
    print(f"CertificateVerify-sign-SHA-256 {scheme} 1 {k} 1 x61 {secret} => fail")
    print(f"CertificateVerify-verify-SHA-256 {scheme} 1 {x(message(15, u(2, scheme) + vec(2, s)))} 1 x61 {public} => b0")
    scheme = list(SCHEMES)[i % 11]
    _, _, key, secret, public = identity(SCHEMES[scheme])
    s = sign(scheme, key, m)
    print(f"sign {scheme} {randomness(scheme, key, m, s)} {x(m)} {secret} => {x(s)}\nverify {scheme} {x(m)} {x(s)} {public} => b11")
    for a, t, result in (scheme, s, 1), (scheme + 1, s, 0), (scheme, s + b"\0", 0), (scheme, s[:-1], 0):
        print(f"CertificateVerify-verify-SHA-256 {scheme} 1 {x(message(15, u(2, a) + vec(2, t)))} 1 x61 {public} => b{result}")
    group = [*CURVES, 0x1d, 0x1e, 0x100][i % 6]
    private, share, exchange = key_pair(group)
    bad, n = [share + b"\0", share[1:]], len(share)
    if group in CURVES:
        bad += [flip(share), b"\3" + share[1:], b"\5" + share[1:], b"\4" + b"\xff" * (n - 1), bytes(n)]
    elif group < 0x100:
        bad += [bytes(n), b"\1" + bytes(n - 1)]
    else:
        p = prime(n)
        bad += [u(n, y) for y in (0, 1, p - 1, p, p + 2)]
        print(f"key-share {group} x01 => {x(u(2, group) + vec(2, u(n, 2)))}\nshared-secret {group} x03 {x(u(n, 2))} => {x(u(n, 8))}")
        print(f"shared-secret {group} x01 {x(u(n, p - 2))} => {x(u(n, p - 2))}")
    print(*(f"shared-secret {group} {x(private)} {x(s)} => fail" for s in bad), sep="\n")

if __name__ == "__main__":
    start = rng.randrange(110)
    for i in range(start, start + int(sys.argv[2])):
        certificates_only(i)
        suite, group, scheme = list(SUITES)[i % 5], [*CURVES, 0x1d, 0x1e, *range(0x100, 0x105)][i % 10], list(SCHEMES)[i % 11]
        client, later, retry = rng.choice([None, rng.choice(list(SCHEMES)[:8])]), i % 2 == 0, i % 3 == 0
        context = server(scheme, client, later)
        c = Connection(context, suite)
        c.handshake(group, key_pair(group), scheme, retry, None, client)
        c.exchange()
        list(c.receive())
        base, N = c.cap, rng.randrange(3)
        for n in range(1, N + 1):
            base = c.update(n)
        if client and later:
            c.server.verify_client_post_handshake()
            c.server.write(b"a")
            request = next(c.receive())
            certificate, verify, finished = c.authenticate(c.messages("cF") + [request], request, client, base)
            c.send(22, certificate + verify + finished)
            c.exchange()
            assert c.server.getpeercert(True)
            print(f"post-handshake-Finished-{c.name} {N} {x(c.cap)} {x(request)} {x(certificate)} {x(verify)}",
                  f"{xs(map(c.M.get, PLACES))} => {x(finished)}")
        if not client:
            print(f"schedule-{c.name} b0000000000001 fail {x(c.shared)} {xs(map(c.M.get, PLACES))} => {x(c.resumption)}")
            pair = rng.choice([None, key_pair(0x1d)])
            Connection(context, suite).handshake(0x1d, pair, scheme, pair and retry, c.psk())
        if hasattr(context, "set_psk_server_callback") and c.L == 32:
            key = rng.randbytes(rng.choice([16, 32, 48]))
            context = server(scheme)
            context.set_psk_server_callback(lambda _: key)
            Connection(context, suite).handshake(0x1d, key_pair(0x1d), scheme, not retry, (key, b"external", 0, b"ext binder"))
