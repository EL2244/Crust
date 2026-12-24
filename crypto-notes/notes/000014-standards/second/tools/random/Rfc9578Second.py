#!/usr/bin/env python3
"""Rfc9578Second.py SEED COUNT: runs of the two protocols with their failures, from oprf_second.py and PyCryptodome."""
import base64, hashlib, random, sys
from Crypto.Hash import SHA384
from Crypto.PublicKey import RSA
from Crypto.Signature import pss
from Crypto.Util.asn1 import DerBitString, DerInteger, DerNull, DerObjectId, DerSequence
from oprf_second import P384 as G, frame, two
rng, count = random.Random(int(sys.argv[1])), int(sys.argv[2])  # the Mersenne Twister
x = lambda s: "x" + s.hex()
sha = lambda s: hashlib.sha256(s).digest()
line = lambda op, *args, out: print(op, *args, "=>", *out)
flip = lambda s, i: s[:i] + bytes([s[i] ^ 1]) + s[i + 1:]
REFUSED, MALFORMED = ["fail", 1], ["fail", 2]

line("types", 1, out=["x0001", 48, 32])
line("types", 2, out=["x0002", 256, 32])
for _ in range(5 * count):
    t, name, origin = rng.randrange(2**16), rng.randbytes(rng.choice([0, 1, 9, 300])), rng.randbytes(rng.choice([0, 1, 300]))
    context, extra = rng.randbytes(rng.choice([0, 0, 32, 32, 1, 31, 33])), rng.choice([0, 0, 0, 0, 1, -1])
    s = two(t) + frame(name) + bytes([len(context)]) + context + frame(origin)
    good = name and len(context) in (0, 32) and not extra
    line("challenge", x(s[:-1] if extra < 0 else s + bytes(extra)),
         out=[t, x(name), x(context) if context else "fail", x(origin), x(s)] if good else ["fail"])
    t, u = rng.choice([1, 2]), rng.choice([1, 2, 2, 256, 257])
    line("matches", t, x(two(u) + name), out=[f"b{int(t == u)}"])
    parts = [rng.randbytes(n) for n in (32, 32, 32, [48, 256][t - 1])]
    s = two(u) + b"".join(parts)
    line("token", t, x(s[:-1] if extra < 0 else s + bytes(extra)), out=[*map(x, parts), x(s)] if t == u and not extra else ["fail"])
    keys, now = [(rng.choice([1, 2]), rng.randbytes(2), rng.choice([None, 4, 5, 6])) for _ in range(rng.randrange(4))], 5
    k = next((k for u, k, time in keys if u == t and (time is None or time <= now)), None)
    line("preferred", t, now, *(s for u, k, time in keys for s in (u, x(k), time or "fail")), out=[x(k) if k else "fail"])
line("matches", 1, "x00", out=["b0"])
line("input", 1, "x61", "x", "x", "fail", x(bytes(32)), out=["fail", 0])
for now, k in ((1686913810, "x02"), (1686913812, "x01")):  # the example in section 4
    line("preferred", 2, now, 2, "x01", 1686913811, 2, "x02", "fail", out=[k])

def requests(op, t, good, response, keys):
    line(op, x(good), *keys, out=[x(response)])
    for bad in (b"", good[:2], good[:3], good[:-1], good + b"\0", flip(good, 0), two(3 - t) + good[2:], flip(good, 2)):
        line(op, x(bad), *keys, out=REFUSED)

line("private.keys", "fail", out=["fail", 0])
for _ in range(max(1, count // 10)):
    seed, challenge, nonce = rng.randbytes(48), rng.randbytes(rng.randrange(50)), rng.randbytes(32)
    sk, blind, r = G.derive(1, seed, b"PrivacyPass"), rng.randrange(1, G.n), rng.randrange(1, G.n)
    pk = G.mul(sk, G.g)
    line("private.keys", x(seed), out=[x(G.scalar(sk)), x(G.element(pk))])
    id = lambda k: sha(G.element(G.mul(k, G.g)))
    message = two(1) + nonce + sha(challenge) + id(sk)
    B = G.mul(blind, G.input(1, message))
    request, client = two(1) + id(sk)[-1:] + G.element(B), [x(G.element(pk)), x(challenge), x(nonce), x(G.scalar(blind))]
    line("private.request", *client, out=[x(request)])
    line("private.request", *client[:2], "fail", client[3], out=["fail", 0])
    answer = lambda k: G.element(G.mul(k, B)) + b"".join(map(G.scalar, G.prove(1, k, G.mul(k, G.g), [B], [G.mul(k, B)], r)))
    other = next(k for k in range(1, 999) if id(k)[-1] not in (id(sk)[-1], id(sk)[-1] ^ 1))
    twin = next(k for k in range(1, 9999) if id(k)[-1] == id(sk)[-1])
    requests("private.respond", 1, request, answer(sk), [x(G.scalar(k)) for k in (r, other, sk, twin)])
    line("private.respond", x(request), *(x(G.scalar(k)) for k in (r, twin, sk)), out=[x(answer(twin))])
    line("private.respond", x(request), x(G.scalar(r)), out=REFUSED)
    line("private.respond", x(request[:3] + bytes(49)), x(G.scalar(r)), x(G.scalar(sk)), out=REFUSED)
    token, good = message + G.output(message, None, G.mul(sk, G.input(1, message))), answer(sk)
    line("private.finalize", *client, x(good), out=[x(token)])
    for bad, out in ((good[:-1], MALFORMED), (good + b"\0", MALFORMED), (bytes(49) + good[49:], ["fail", 3, "fail", 2]),
                     (good[:49] + b"\xff" * 48 + good[97:], ["fail", 3, "fail", 1]), (good[:97] + b"\xff" * 48, ["fail", 3, "fail", 1]),
                     (flip(good, 144), ["fail", 3, "fail", 0]), (answer(twin), ["fail", 3, "fail", 0])):
        line("private.finalize", *client, x(bad), out=out)
    line("private.valid", x(G.scalar(sk)), x(token), out=["b1"])
    for i in (2, 40, 97, 98, 145):
        line("private.valid", x(G.scalar(sk)), x(flip(token, i)), out=["b0"])

def spki(n, e, null=(0, 0), salt=48, algorithm="1.2.840.113549.1.1.10", digest="2.16.840.1.101.3.4.2.2"):
    H = lambda b: DerSequence([DerObjectId(digest)] + [DerNull()] * b).encode()
    tagged = lambda i, s: bytes([0xa0 + i, len(s)]) + s
    mgf = DerSequence([DerObjectId("1.2.840.113549.1.1.8"), H(null[1])]).encode()
    parameters = DerSequence([tagged(0, H(null[0])), tagged(1, mgf), tagged(2, DerInteger(salt).encode())])
    return DerSequence([DerSequence([DerObjectId(algorithm), parameters]), DerBitString(DerSequence([n, e]).encode())]).encode()

example = base64.urlsafe_b64decode(  # the token-key in section 4
    "MIIBUjA9BgkqhkiG9w0BAQowMKANMAsGCWCGSAFlAwQCAqEaMBgGCSqGSIb3DQEBCDALBglghkgBZQMEAgKiAwIBMAOCAQ8AMIIBCgKCAQEAmKHG"
    "AMyeoJt1pj3n7xTtqAPr_DhZAPhJM7Pc8ENR2BzdZwPTTF7KFKms5wt-mL01at0SC-cdBuIj6WYK8Ovz0AyaBuvTvW6SKCh7ZPXEqCGRsq5I0nth"
    "REtrYkGo113oMVPVp3sy4VHPgzd8KdzTLGzOrjiUOsSFWbjf21iaVjXJ2VdwdS-8O-430wkucYjGeOJwi8rWx_ZkcHtav0S67Q_SlExJel6nyRzp"
    "uuID9OQm1nxfs1Z4PhWBzt93T2ozTnda3OklF5n0pIXD6bttmTekIw_8Xx2LMis0jfJ1QL99aA-muXRFN4ZUwORrF7cAcCUD_-56_6fh9s34FmqB"
    "GwIDAQAB")
line("public.key", x(example), out=[int.from_bytes(example[81:337], "big"), 65537, "b00", x(sha(example))])
for bits in (1, 7, 8, 15, 16, 17, 1007, 1008, 1016, 1017, 2031, 2032, 2040, 2041, 2047):
    n, e, null = rng.getrandbits(2047) | 1 << 2047, rng.getrandbits(bits) | 1 << bits - 1, (rng.randrange(2), rng.randrange(2))
    line("public.key", x(spki(n, e, null)), out=[n, e, "b%d%d" % null, x(sha(spki(n, e, null)))])
for bad in (spki(n // 2, 3), spki(2 * n, 3), spki(n, n), spki(n, 3, salt=0), spki(n, 3, salt=20), spki(n, 3) + b"\0",
            spki(n, 3, algorithm="1.2.840.113549.1.1.1"), spki(n, 3, digest="2.16.840.1.101.3.4.2.1")):
    line("public.key", x(bad), out=["fail"])

K = RSA.generate(2048, rng.randbytes)
for size in (48, 0):
    null, challenge, nonce, salt = (rng.randrange(2), rng.randrange(2)), rng.randbytes(30), rng.randbytes(32), rng.randbytes(size)
    key, r = spki(K.n, K.e, null), rng.randrange(1, K.n)
    message = two(2) + nonce + sha(challenge) + sha(key)
    signature = pss.new(K, salt_bytes=size, rand_func=lambda n: salt).sign(SHA384.new(message))
    s = int.from_bytes(signature, "big") * r % K.n
    request, good = two(2) + sha(key)[-1:] + pow(s, K.e, K.n).to_bytes(256, "big"), s.to_bytes(256, "big")
    client = [size, x(key), x(challenge), x(nonce), x(salt), r]
    line("public.request", *client, out=[x(request)])
    line("public.request", *client[:3], "fail", *client[4:], out=["fail", 0])
    line("public.request", *client[:4], "fail", r, out=["fail", 4])
    other = next(k for e in range(3, 999, 2) if sha(k := spki(K.n, e))[-1] not in (sha(key)[-1], sha(key)[-1] ^ 1))
    requests("public.respond", 2, request, good, [x(other), K.n, 1, x(key), K.n, K.d])
    line("public.respond", x(request[:3] + b"\xff" * 256), x(key), K.n, K.d, out=["fail", 4])
    line("public.respond", x(request), x(key), K.n, K.d + 1, out=["fail", 4])
    line("public.finalize", *client, x(good), out=[x(message + signature)])
    for bad, out in ((good[:-1], MALFORMED), (good + b"\0", MALFORMED), (flip(good, 255), ["fail", 4])):
        line("public.finalize", *client, x(bad), out=out)
    line("public.valid", x(key), x(message + signature), out=["b110" if size else "b001"])
    for i in (2, 40, 97, 98, 353):
        line("public.valid", x(key), x(flip(message + signature, i)), out=["b000"])
