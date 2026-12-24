#!/usr/bin/env python3
"""Rfc9807.py SEED COUNT [Argon2id]: whole runs, changed messages and refusals, written from the same text over the
hashes of Python and the curves of OpenSSL. A blinded element is a random multiple of the generator, so that no
hash to a curve is needed. The third argument gives the lines that run Argon2id with 2 GiB (vectors/Rfc9807)."""
import hashlib, hmac, random, sys
from cryptography.hazmat.primitives.asymmetric import ec, x25519
from cryptography.hazmat.primitives.kdf.argon2 import Argon2id
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
rng = random.Random(int(sys.argv[1]))
show = lambda v: "0" if v is None else str(v) if isinstance(v, (int, str)) else "x" + v.hex()
prefixed = lambda s, n=2: len(s).to_bytes(n, "big") + s
xor = lambda a, b: bytes(u ^ v for u, v in zip(a, b, strict=True))
flip = lambda s, i: s[:i] + bytes([s[i] ^ 1 << rng.randrange(8)]) + s[i + 1:]

class Suite:
    """An OPRF ciphersuite on a NIST curve, and the group for 3DH on the same curve."""
    def __init__(self, curve, name, h, L):
        self.curve, self.id, self.h, self.L, self.n = curve, name.encode(), h, L, curve.group_order
        self.Ns = -(-curve.key_size // 8)
    def mul(self, k):
        return ec.derive_private_key(k % self.n, self.curve()).public_key().public_bytes(
            Encoding.X962, PublicFormat.CompressedPoint)
    def derive(self, seed, info):
        H, dst = lambda m: hashlib.new(self.h, m).digest(), b"DeriveKeyPairOPRFV1-\0-" + self.id
        dst += bytes([len(dst)])
        b0 = H(bytes(hashlib.new(self.h).block_size) + seed + prefixed(info) + b"\0" + self.L.to_bytes(2, "big") + b"\0" + dst)
        b = [H(b0 + b"\1" + dst)]
        while len(b) * len(b0) < self.L:
            b.append(H(xor(b0, b[-1]) + bytes([len(b) + 1]) + dst))
        return int.from_bytes(b"".join(b)[:self.L], "big") % self.n
    def finalize(self, password, element):
        return hashlib.new(self.h, prefixed(password) + prefixed(element) + b"Finalize").digest()
    # A key pair carries its scalar, from which shared secrets are computed.
    def pair(self, seed):
        k = self.derive(seed, b"OPAQUE-DeriveDiffieHellmanKeyPair")
        return k.to_bytes(self.Ns, "big"), self.mul(k)
    def dh(self, a, b):
        return self.mul(int.from_bytes(a[0], "big") * int.from_bytes(b[0], "big"))

class Curve25519:
    Ns = 32
    def pair(self, seed):
        k = bytes([seed[0] & 248]) + seed[1:31] + bytes([seed[31] & 127 | 64])
        return k, x25519.X25519PrivateKey.from_private_bytes(seed).public_key().public_bytes_raw()
    def dh(self, a, b):
        return x25519.X25519PrivateKey.from_private_bytes(a[0]).exchange(x25519.X25519PublicKey.from_public_bytes(b[1]))

P256, P384, P521 = (Suite(ec.SECP256R1, "P256-SHA256", "sha256", 48), Suite(ec.SECP384R1, "P384-SHA384", "sha384", 72),
                    Suite(ec.SECP521R1, "P521-SHA512", "sha512", 98))
scrypt = lambda m: hashlib.scrypt(m, salt=bytes(16), n=32768, r=8, p=1, dklen=32, maxmem=2**26)
argon2id = lambda T: lambda m: Argon2id(salt=bytes(16), length=T, iterations=1, lanes=4, memory_cost=2**21).derive(m)

class Config:
    def __init__(self, name, oprf, kdf, mac, h, ksf, group):
        self.name, self.G, self.ksf, self.E, self.context = name, oprf, ksf, group, b""
        self.extract = lambda salt, ikm: hmac.digest(salt, ikm, kdf)
        self.mac, self.hash = lambda k, m: hmac.digest(k, m, mac), lambda m: hashlib.new(h, m).digest()
        self.Nx, self.Nm, self.Nh = (hashlib.new(s).digest_size for s in (kdf, mac, h))
    def out(self, op, args, results):
        print(f"{self.name}-{op}", show(self.context), *map(show, args), "=>", *map(show, results))
    def expand(self, prk, info, L):
        t = [b""]
        while len(t) <= -(-L // self.Nx):
            t.append(self.extract(prk, t[-1] + info + bytes([len(t)])))
        return b"".join(t)[:L]
    def label(self, secret, label, context, L):
        return self.expand(secret, L.to_bytes(2, "big") + prefixed(b"OPAQUE-" + label, 1) + prefixed(context, 1), L)
    def keys(self, ikm, preamble):
        prk, digest = self.extract(b"", ikm), self.hash(preamble)
        hs = self.label(prk, b"HandshakeSecret", digest, self.Nx)
        return [self.label(*a, self.Nx) for a in ((hs, b"ServerMAC", b""), (hs, b"ClientMAC", b""), (prk, b"SessionKey", digest))]
    def randomize(self, password, element):
        y = self.G.finalize(password, element)
        return self.extract(b"", y + self.ksf(y))

    def run(self, changes=True):
        C, G, E, out, r = self, self.G, self.E, self.out, rng.randbytes
        C.context = r(rng.choice([0, 1, 40, 300]))
        password, cred, oprf_seed = r(rng.randrange(40)), r(rng.randrange(40)), r(C.Nh)
        idS, idU = (rng.choice([None, r(1), r(rng.randrange(1, 300))]) for _ in "SU")
        server, t, blinds = E.pair(r(32)), rng.randrange(1, G.n), [rng.randrange(1, G.n) for _ in "12"]
        pkS, Npk, Noe = server[1], len(server[1]), G.Ns + 1
        k = G.derive(C.expand(oprf_seed, cred + b"OprfKey", G.Ns), b"OPAQUE-DeriveKeyPair")
        rp = C.randomize(password, G.mul(k * t))
        # Registration
        request, response, nonce = G.mul(blinds[0] * t), G.mul(k * blinds[0] * t) + pkS, r(32)
        masking, (auth, export) = C.expand(rp, b"MaskingKey", C.Nh), (C.expand(rp, nonce + s, C.Nh) for s in (b"AuthKey", b"ExportKey"))
        client = E.pair(C.expand(rp, nonce + b"PrivateKey", 32))
        ids = idS or pkS, idU or client[1]
        creds = pkS + prefixed(ids[0]) + prefixed(ids[1])
        envelope = nonce + C.mac(auth, nonce + creds)
        record = client[1] + masking + envelope
        out("CreateRegistrationResponse", [request, pkS, cred, oprf_seed], [response])
        out("FinalizeRegistrationRequest", [password, blinds[0], response, idS, idU, nonce], [record, export])
        # Login
        nU, seedU, nM, nS, seedS = (r(32) for _ in range(5))
        eU, eS = E.pair(seedU), E.pair(seedS)
        ke1 = G.mul(blinds[1] * t) + nU + eU[1]
        pad = C.expand(masking, nM + b"CredentialResponsePad", Npk + len(envelope))
        cr = G.mul(k * blinds[1] * t) + nM + xor(pad, pkS + envelope)
        tail = prefixed(ids[1]) + ke1 + prefixed(ids[0]) + cr + nS + eS[1]
        preamble, ikm = b"OPAQUEv1-" + prefixed(C.context) + tail, E.dh(eU, eS) + E.dh(eU, server) + E.dh(client, eS)
        Km2, Km3, session = C.keys(ikm, preamble)
        macS = C.mac(Km2, C.hash(preamble))
        ke2, ke3 = cr + nS + eS[1] + macS, C.mac(Km3, C.hash(preamble + macS))
        server_args = [idS, server[0], pkS, record, cred, oprf_seed, ke1, idU, nM, nS, seedS]
        client_args = [password, blinds[1], eU[0], ke1, idU, idS, ke2]
        out("GenerateKE2", server_args, [ke2, ke3, session])
        out("GenerateKE3", client_args, [ke3, session, export])
        if not changes:
            return
        out("DeriveDiffieHellmanKeyPair", [seedU], eU)
        out("DiffieHellman", [eU[0], pkS], [1, E.dh(eU, server)])
        out("credentials", [pkS, client[1], idS, idU], [creds])
        out("Store", [rp, pkS, idS, idU, nonce], [envelope, client[1], masking, export])
        out("Recover", [rp, pkS, envelope, idS, idU], [client[0], creds, export])
        out("acceptRecord", [record], [client[1], masking, nonce, envelope[32:]])
        out("fakeRecord", [pkS, masking], [pkS + masking + bytes(len(envelope))])
        out("randomize", [password, blinds[0], response[:Noe]], [rp])
        out("RecoverCredentials", [password, blinds[1], cr, idS, idU], [client[0], creds, export])
        out("AuthClientStart", [ke1[:Noe], nU, seedU], [ke1, eU[0], ke1])
        out("Preamble", [ids[1], ke1, ids[0], ke2], [preamble, b"HMQV" + tail])
        out("DeriveKeys", [ikm, preamble], [Km2, Km3, session])
        out("ServerFinish", [ke3, session, ke3], [session])
        l, c, L = r(rng.choice([1, 9, 248])), r(rng.choice([0, 9, 255])), rng.choice([0, 1, 99, 255 * C.Nx])
        out("Expand-Label", [rp, l, c, L], [C.label(rp, l, c, L)])
        # Refusals: failed draws, other inputs, a change in each field, and wrong lengths.
        change = lambda args, i, v: args[:i] + [v] + args[i + 1:]
        for i in 8, 9, 10:
            out("GenerateKE2", change(server_args, i, "fail"), ["fail"])
        for op, args in ("Store", [rp, pkS, idS, idU, "fail"]), ("fakeRecord", [pkS, "fail"]), (
                "AuthClientStart", [request, "fail", seedU]), ("AuthClientStart", [request, nU, "fail"]):
            out(op, args, ["fail"])
        for i, v in (0, password + b"!"), (1, blinds[0]), (2, eS[0]), (3, flip(ke1, Noe)), (4, r(5)), (5, r(5)):
            out("GenerateKE3", change(client_args, i, v), ["fail"])
        at = 1
        for n in Noe - 1, 32, Npk, 32, C.Nm, 32, Npk, C.Nm:
            out("GenerateKE3", change(client_args, 6, flip(ke2, at + rng.randrange(n))), ["fail"])
            at += n
        out("ServerFinish", [ke3, session, flip(ke3, rng.randrange(C.Nm))], ["fail"])
        out("Recover", [rp, pkS, flip(envelope, rng.randrange(len(envelope))), idS, idU], ["fail"])
        for wrong in lambda s: s[:-1], lambda s: s + b"\0":
            for op, args, i in (("GenerateKE2", server_args, 3), ("GenerateKE2", server_args, 6), ("GenerateKE3", client_args, 6),
                    ("ServerFinish", [ke3, session, ke3], 2), ("CreateRegistrationResponse", [request, pkS, cred, oprf_seed], 0),
                    ("FinalizeRegistrationRequest", [password, 1, response, idS, idU, nonce], 2)):
                out(op, change(args, i, wrong(args[i])), ["fail"])
        # Strings that are no elements, and for Curve25519 a point of small order.
        bad, nist = b"\2" + b"\xff" * G.Ns, E is G
        # 10.13: any password, no other backup, and an evaluated_message that enters the preamble only.
        for x, backup in (cr[:Noe], rp), (cr[:Noe], flip(rp, 0)), (bad, rp):
            p = preamble.replace(cr, x + cr[Noe:])
            keys = C.keys(ikm, p)
            mac = C.mac(keys[0], C.hash(p))
            out("GenerateKE3", [r(9), 1, eU[0], ke1, backup, idU, idS, x + ke2[Noe:-C.Nm] + mac],
                [C.mac(keys[1], C.hash(p + mac)), keys[2], export] if backup == rp else ["fail"])
        out("GenerateKE3", [password, 1, eU[0], ke1, rp, idU, idS, flip(ke2, len(ke2) - 1)], ["fail"])
        out("Store-toCompletion", [rp, pkS, idS, idU, nonce, r(32)], [envelope, export])
        out("Store-toCompletion", [rp, pkS, idS, idU, "fail", nonce], ["fail"])
        key = bad if nist else bytes(32)
        out("DiffieHellman", [eU[0], key], [int(not nist), "fail"])
        out("acceptRecord", [key + record[Npk:]], ["fail"] if nist else [key, masking, nonce, envelope[32:]])
        out("GenerateKE2", change(server_args, 3, key + record[Npk:]), ["fail"])
        out("GenerateKE2", change(server_args, 6, ke1[:-Npk] + key), ["fail"])
        out("GenerateKE2", change(server_args, 6, bad + ke1[Noe:]), ["fail"])
        out("CreateRegistrationResponse", [bad, pkS, cred, oprf_seed], ["fail"])
        out("FinalizeRegistrationRequest", [password, 1, bad + pkS, idS, idU, nonce], ["fail"])
        if nist:
            out("FinalizeRegistrationRequest", [password, 1, request + bad, idS, idU, nonce], ["fail"])
        # B.1
        u, s, a, b, c, d = (rng.randrange(1, G.n) for _ in range(6))
        e = [int.from_bytes(C.hash(prefixed(pkS) + prefixed(cred) + prefixed(w)), "big") % G.n.bit_length() for w in (b"client", b"server")]
        out("HMQV-exponents", [pkS, cred], e)
        out("HMQV-IKM", [u, s, a, b, G.mul(c), G.mul(d)], [G.mul((a + u * b) * (c + s * d)), G.mul((a + s * b) * (c + u * d))])
        # The longest identities and context, and a context that is too long.
        if C.name == "mixed":
            big = r(65535)
            out("credentials", [pkS, pkS, big, big], [pkS + 2 * prefixed(big)])
            for C.context in big, big + b"!":
                tail = prefixed(big) + ke1 + prefixed(big) + ke2[:-C.Nm]
                out("Preamble", [big, ke1, big, ke2],
                    [b"OPAQUEv1-" + prefixed(C.context) + tail if C.context == big else "fail", b"HMQV" + tail])
            out("GenerateKE2", server_args, ["fail"])
            out("HMQV-exponents", [C.context, cred], ["fail", "fail"])
            out("HMQV-exponents", [cred, C.context], ["fail", "fail"])

same = lambda m: m
if sys.argv[3:]:
    Config("P256-Argon2id", P256, *["sha256"] * 3, argon2id(32), P256).run(False)
    print(f"ristretto255-Argon2id-Stretch x x{'ab' * 64} => {show(argon2id(64)(b'\xab' * 64))}")
    sys.exit()
mixed = Config("mixed", P256, "sha224", "sha384", "sha512", lambda m: hashlib.sha1(m).digest(), Curve25519())
for i in range(-(-int(sys.argv[2]) // 10)):
    mixed.run()
Config("P256", P256, *["sha256"] * 3, same, P256).run()
Config("P384", P384, *["sha384"] * 3, same, P384).run(False)
Config("P521", P521, *["sha512"] * 3, same, P521).run(False)
Config("P256-scrypt", P256, *["sha256"] * 3, scrypt, P256).run(False)

# The primitives of the recommended configurations, and the inputs that HKDF does not take.
for name, h, G, Ne in ("ristretto255-Argon2id", "sha512", "ristretto255-SHA512", 32), (
        "P256-Argon2id", "sha256", "P256-SHA256", 33), ("P256-scrypt", "sha256", "P256-SHA256", 33):
    C, (a, b) = Config(name, None, h, h, h, None, None), (rng.randbytes(70), rng.randbytes(70))
    C.out("sizes", [], [G.encode(), 1, Ne, 32, C.Nx, C.Nm, C.Nh, Ne, 32, Ne])
    C.out("Extract", [a, b], [C.extract(a, b)]), C.out("MAC", [a, b], [C.mac(a, b)]), C.out("Hash", [a], [C.hash(a)])
    C.out("Expand", [a[:C.Nx], b, 255 * C.Nx], [C.expand(a[:C.Nx], b, 255 * C.Nx)])
    C.out("Expand", [a[:C.Nx - 1], b, 1], ["fail"]), C.out("Expand", [a, b, 255 * C.Nx + 1], ["fail"])
    C.out("Preamble", [a, bytes(2 * Ne + 32), b, bytes(3 * Ne + 96 + 2 * C.Nm)],
          [p + prefixed(a) + bytes(2 * Ne + 32) + prefixed(b) + bytes(3 * Ne + 96 + C.Nm) for p in (b"OPAQUEv1-\0\0", b"HMQV")])
    C.context = a
    C.out("Preamble", [a, bytes(2 * Ne + 32), b, bytes(3 * Ne + 96 + 2 * C.Nm)],
          [p + prefixed(a) + bytes(2 * Ne + 32) + prefixed(b) + bytes(3 * Ne + 96 + C.Nm) for p in (b"OPAQUEv1-" + prefixed(a), b"HMQV")])
for T in 3, 4, 32, 64, 2**32 - 1, 2**32:
    m = rng.randbytes(T % 50 * 3)
    H0 = lambda: hashlib.blake2b(b"".join(v.to_bytes(4, "little") for v in (4, T, 2**21, 1, 0x13, 2, len(m))) + m
                                 + (16).to_bytes(4, "little") + bytes(16 + 8)).digest()
    print(f"Argon2id-H0 {T} {show(m)} => {show(H0()) if 4 <= T < 2**32 else 'fail'}")
for Npk, Nsk in (7140, 1), (7141, 1), (1, 7140), (1, 7141):
    print(f"SizesFit 28 {Npk} {Nsk} => {int(max(Npk, Nsk) <= 255 * 28)}")
for n in 0, 1, 7, 8, 248, 249, 255, 256, 65535, 65536:
    print(f"length {n} => {int(1 <= n <= 65535)} {int(1 <= n <= 248)} {int(8 <= n <= 255)}")
print("P521-HMQV-exponents x x x => fail")
print("zeroes 0 => x\nzeroes 3 => x000000\nP256-HMQV-L x => 256\nP521-HMQV-L x => 521\nristretto255-HMQV-L x => 253")

# ristretto255: the identity as a public key and as a shared secret. The generator is from RFC 9496, A.1.
B, one, zero = "xe2f2ae0a6abc4e71a884a961c500515f58e30b6aa582dd8db6a65945e08d2d76", "x01" + "00" * 31, "x" + "00" * 32
print(f"ristretto255-DiffieHellman x {one} {B} => 1 {B}\nristretto255-DiffieHellman x {zero} {B} => 1 fail")
print(f"ristretto255-DiffieHellman x {one} {zero} => 0 fail")
# The rare cases (lean/Run/Rfc9497.lean): Blind fails on 0xff…, and DeriveKeyPair on a seed with a large beginning.
C = Config("rare", None, *["sha512"] * 3, None, None)
C.out("CreateRegistrationRequest", [b"\xff", 1], ["fail"]), C.out("GenerateKE1", [b"\xff", 1, B[:65], B[:65]], ["fail"])
C.out("DeriveDiffieHellmanKeyPair", [b"\x80" * 32], ["fail"]), C.out("AuthClientStart", [B, zero, b"\x80" * 32], ["fail"])
large = lambda info: next(s for s in iter(lambda: rng.randbytes(64), 0) if sum(C.expand(s, info, 2)) > 255)
C.out("Store", [large(bytes(32) + b"PrivateKey"), B, None, None, zero], ["fail"])
C.out("CreateRegistrationResponse", [B, B, b"", large(b"OprfKey")], ["fail"])
# The derivation fails for two nonces and not for the third. With both identities, the tag needs no group.
rp, draw = rng.randbytes(64), lambda: rng.randbytes(32)
nonces = [next(n for n in iter(draw, 0) if test(sum(C.expand(rp, n + b"PrivateKey", 2)))) for test in
          (lambda s: s > 255, lambda s: s > 255, lambda s: s <= 255)]
tag = C.mac(C.expand(rp, nonces[2] + b"AuthKey", 64), nonces[2] + bytes.fromhex(B[1:]) + prefixed(b"S") + prefixed(b"U"))
for skipped in nonces[:1], nonces[:2]:
    C.out("Store-toCompletion", [rp, B, b"S", b"U", *skipped, nonces[2]],
          [nonces[2] + tag, C.expand(rp, nonces[2] + b"ExportKey", 64)])
C.out("Store-toCompletion", [rp, B, b"S", b"U", *nonces[:2], "fail", nonces[2]], ["fail"])
