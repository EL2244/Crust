#!/usr/bin/env python3
"""Rfc7518.py SEED COUNT: the algorithms on random inputs. The primitives are from the packages cryptography and
pycryptodome and from Python, and are composed as the text says."""
import hashlib, hmac, math, os, random, sys
from Crypto.Util.number import getPrime
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ec, padding, rsa, utils
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.keywrap import aes_key_wrap
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "convert"))
import Rfc7516
from Rfc7515 import ORDER, b64, signer, uint, unb64, x
from Rfc7518 import bits, concat_kdf, private, public
rng = random.Random(int(sys.argv[1]))
some = lambda n=40: rng.randbytes(rng.randrange(n))
flip = lambda s: (int.from_bytes(s) ^ 1 << rng.randrange(8 * len(s))).to_bytes(len(s))
oct_ = lambda k: {"kty": "oct", "k": b64(k)}
integer = lambda v: b64(v.to_bytes(max(1, (v.bit_length() + 7) // 8)))
without = lambda o, *names: {n: v for n, v in o.items() if n not in names}
CURVES = {"P-256": (ec.SECP256R1(), 32), "P-384": (ec.SECP384R1(), 48), "P-521": (ec.SECP521R1(), 66)}
HASH = {"1": hashes.SHA1(), "256": hashes.SHA256(), "384": hashes.SHA384(), "512": hashes.SHA512()}

def rsa_key(*sizes):
    """A JWK with primes of these sizes, and a key of the library if there are two."""
    while True:
        r = [getPrime(s, rng.randbytes) for s in sizes]
        if math.prod(r).bit_length() == sum(sizes) and all((p - 1) % 65537 for p in r):
            break
    d = pow(65537, -1, math.lcm(*(p - 1 for p in r)))
    v = dict(n=math.prod(r), e=65537, d=d, p=r[0], q=r[1], dp=d % (r[0] - 1), dq=d % (r[1] - 1), qi=pow(r[1], -1, r[0]))
    jwk = {"kty": "RSA"} | {n: integer(i) for n, i in v.items()}
    if r[2:]:
        return jwk | {"oth": [{"r": integer(p), "d": integer(d % (p - 1)), "t": integer(pow(math.prod(r[:i]), -1, p))}
                              for i, p in enumerate(r) if i > 1]}, None
    return jwk, rsa.RSAPrivateNumbers(r[0], r[1], d, v["dp"], v["dq"], v["qi"], rsa.RSAPublicNumbers(65537, v["n"])).private_key()

def ec_key(crv, d=None):
    k = ec.derive_private_key(d or rng.randrange(1, ORDER[crv]), CURVES[crv][0])
    n, size = k.private_numbers(), CURVES[crv][1]
    return {"kty": "EC", "crv": crv, "x": b64(n.public_numbers.x.to_bytes(size)), "y": b64(n.public_numbers.y.to_bytes(size)),
            "d": b64(n.private_value.to_bytes(size))}, k

LARGE, SMALL, MULTI = rsa_key(1024, 1024), rsa_key(1024, 1023), rsa_key(600, 600, 500, 400)[0]
EC = {crv: ec_key(crv) for crv in CURVES}
KEYS = [LARGE[0], oct_(rng.randbytes(64)), *(k for k, _ in EC.values())]

def integers():
    for v in 0, 1, 127, 128, 255, 256, 65535, 65536, rng.randrange(2**rng.randrange(1, 200)):
        print(f"Base64urlUInt {v} => {x(integer(v))}\nBase64urlUInt.decode {x(integer(v))} => {v}")
        print(f"Base64urlUInt.decode {x(b64(bytes(1) + unb64(integer(v))))} => fail")
    print(f"Base64urlUInt.decode {x('')} => fail\nBase64urlUInt.decode {x('AQAB=')} => fail")
    print(*(f"RSA.large {n} => {int(n >= 2**2047)}" for n in (0, 2**2047 - 1, 2**2047, 2**2048, 2**4096)), sep="\n")

def keys():
    good = lambda k: print(f"Public {x(k)} => {x(public(k))}\nPrivate {x(k)} => {x(private(k), public(k))}")
    bad = lambda k, both=True: print(f"Public {x(k)} => {x(None if both else public(k))}\nPrivate {x(k)} => fail")
    for k in *KEYS, MULTI, oct_(b""), without(LARGE[0], "p", "q", "dp", "dq", "qi"), *(ec_key(c, d)[0] for c in CURVES for d in (1, ORDER[c] - 1)):
        good(dict(reversed(k.items())) | {"use": 1})
    for k in *KEYS[:3], MULTI:
        for n in k:
            bad(without(k, n), n in public(k)) if n != "oth" else good(without(k, n))
            bad(k | {n: 1}, n in public(k))
            bad(k | {n: "A"}, n in public(k))
        print(*(f"Public {x(k | {'kty': t})} => fail" for t in ("EC", "RSA", "oct", "OKP", "rsa") if t != k["kty"]), sep="\n")
    k = LARGE[0]
    for n in "n", "e", "d", "p", "q", "dp", "dq", "qi":
        bad(k | {n: "AA"}, n in "ne")
        bad(k | {n: b64(bytes(1) + unb64(k[n]))}, n in "ne")
        if n not in "ned":
            bad(public(k) | {"d": k["d"], n: k[n]}, False)
    for e in 1, 2, uint(k["n"]), uint(k["n"]) + 1:
        bad(k | {"e": integer(e)})
    for e in 3, uint(k["n"]) - 1:
        good(k | {"e": integer(e)})
    bad(k | {"oth": []}, False)
    bad(public(k) | {"d": k["d"], "oth": MULTI["oth"]}, False)
    t = MULTI["oth"][0]
    for o in *(without(t, n) for n in t), *(t | {n: "AA"} for n in t), 1:
        bad(MULTI | {"oth": [t, o]}, False)
    for crv, (k, _) in EC.items():
        size, p = CURVES[crv][1], {32: 2**256 - 2**224 + 2**192 + 2**96 - 1, 48: 2**384 - 2**128 - 2**96 + 2**32 - 1, 66: 2**521 - 1}[CURVES[crv][1]]
        for n in "xyd":
            for v in bytes(1) + unb64(k[n]), unb64(k[n])[1:], b"\xff" * size:
                bad(k | {n: b64(v)}, n != "d")
        bad(k | {"y": b64(flip(unb64(k["y"])))})
        bad(k | {"x": k["y"], "y": k["x"]})
        print(f"Public {x(k | {'y': b64((p - uint(k['y'])).to_bytes(size))})} => {x(public(k) | {'y': b64((p - uint(k['y'])).to_bytes(size))})}")
        for d in 0, ORDER[crv]:
            bad(k | {"d": b64(d.to_bytes(size))}, False)
        print(*(f"Public {x(k | {'crv': c})} => fail" for c in [*CURVES, "p-256", "P-224"] if c != crv), sep="\n")

def ecdsa(k, H, M, size):
    return b"".join(v.to_bytes(size) for v in utils.decode_dss_signature(k.sign(M, ec.ECDSA(H))))

def signatures():
    M, signed = some(), []
    for n, crv in ("256", "P-256"), ("384", "P-384"), ("512", "P-521"):
        H, L = HASH[n], int(n) // 8
        pss = padding.PSS(padding.MGF1(H), L)
        for size in L - 1, L, L + 1, 200:
            k = rng.randbytes(size)
            mac = hmac.digest(k, M, "sha" + n)
            print(f"sign {x(oct_(k), b'', [], 'HS' + n, M)} => {x(mac if size >= L else None)}")
            print(f"validate {x(oct_(k), 1, 'HS' + n, M, mac)} => {int(size >= L)}")
            print(f"HMAC.validateEncoded {x('HS' + n, k, M, b64(mac))} => {int(size >= L)}")
        print(f"HMAC.validateEncoded {x('HS' + n, k, M, b64(flip(mac)))} => 0")
        for alg, pad in ("RS" + n, padding.PKCS1v15()), ("PS" + n, pss):
            s = SMALL[1].sign(M, pad, H)
            print(f"sign {x(*signer(SMALL[0], alg, M, s), alg, M)} => fail\nvalidate {x(SMALL[0], 1, alg, M, s)} => 0")
        signed += [("HS" + n, KEYS[1], hmac.digest(unb64(KEYS[1]["k"]), M, "sha" + n)), ("RS" + n, LARGE[0], LARGE[1].sign(M, padding.PKCS1v15(), H)),
                   ("PS" + n, LARGE[0], LARGE[1].sign(M, pss, H)), ("ES" + n, EC[crv][0], ecdsa(EC[crv][1], H, M, CURVES[crv][1]))]
        print(f"validate {x(LARGE[0], 0, 'PS' + n, M, LARGE[1].sign(M, padding.PSS(padding.MGF1(H), L - 1), H))} => 0")
        print(f"sign {x(LARGE[0], bytes(L + 1), [], 'PS' + n, M)} => fail")
        for c, (k, key) in EC.items():
            if c != crv:
                print(f"sign {x(k, b'', [5], 'ES' + n, M)} => fail\nvalidate {x(k, 0, 'ES' + n, M, ecdsa(key, H, M, CURVES[c][1]))} => 0")
    for alg, key, s in signed:
        print(f"sign {x(*signer(key, alg, M, s), alg, M)} => {x(s)}\nvalidate {x(public(key), 0, alg, M, s)} => 1")
        for t in flip(s), s + bytes(1), s[:-1], s[:len(s) // 2] + bytes(1) + s[len(s) // 2:], b"":
            print(f"validate {x(key, 1, alg, M, t)} => 0")
        print(f"validate {x(key, 0, alg, M + b'0', s)} => 0\nvalidate {x(None, 1, alg, M, s)} => 0\nsign {x(None, b'', [5], alg, M)} => fail")
        for other in KEYS[:3]:
            if other["kty"] != key["kty"]:
                print(f"sign {x(other, bytes(32), [5], alg, M)} => fail\nvalidate {x(other, 0, alg, M, s)} => 0")
    # The other private key parameters do not change the result.
    for key in without(LARGE[0], "p", "q", "dp", "dq", "qi"), LARGE[0] | {"dp": "AQ", "q": "AQ"}:
        print(f"sign {x(key, b'', [], 'RS256', M)} => {x(signed[1][2])}")
    EM = b"\0\1" + b"\xff" * 209 + bytes.fromhex("003031300d060960864801650304020105000420") + hashlib.sha256(M).digest()
    print(f"sign {x(MULTI, b'', [], 'RS256', M)} => {x(pow(int.from_bytes(EM), uint(MULTI['d']), uint(MULTI['n'])).to_bytes(263))}")
    key, k = EC["P-256"]
    for m in bytes(31), bytes(32):
        digest = bytes(24) + hashlib.sha256(m).digest()[:8]
        s = ecdsa(k, utils.Prehashed(HASH["256"]), digest, 32)
        r, n = int.from_bytes(s[:32]), ORDER["P-256"]
        secret = pow(int.from_bytes(s[32:]), -1, n) * (int.from_bytes(digest) + r * uint(key["d"])) % n
        print(f"ECDSA.short {x(key, secret, m, s)} => {x(s, 1) if len(m) < 32 else 'fail 0'}")
    for key in None, KEYS[1]:
        print(f"sign {x(key, b'', [], 'none', M)} => x\nsign {x(key, b'', [], 'None', M)} => fail")
        for accept, alg, s, want in (1, "none", b"", 1), (0, "none", b"", 0), (1, "none", b"0", 0), (1, "None", b"", 0), (1, "EdDSA", b"", 0):
            print(f"validate {x(key, accept, alg, M, s)} => {want}")
    for key, text in (299, 171), (300, 171), (299, 172):
        k, m = rng.randbytes(key), rng.randbytes(text)
        print(f"HMAC.short 300 {x(k, m)} => {x(hmac.digest(k, m, 'sha512') if key + text == 470 else None)}")

def management():
    n = rng.choice([16, 24, 32, 48, 64])
    cek = rng.randbytes(n)
    def both(key, random, header, encrypted, K=cek, sent=True, received=True, secret=None):
        print(f"encryptKey {x(key, random, header, cek, n)} => {x(K, encrypted) if sent else 'fail'}")
        print(f"decryptKey {x(secret or key, header, encrypted, n)} => {x(K if received else None)}")
    def refused(key, random, header, encrypted, fit=False, **more):
        both(key, random, header, encrypted, sent=False, received=False, **more)
        print(f"substituted {x(key, header)} => {int(fit)}")
    cases = []
    for alg, pad in ("RSA1_5", padding.PKCS1v15()), *((a, padding.OAEP(padding.MGF1(HASH[h]), HASH[h], None))
                                                     for a, h in (("RSA-OAEP", "1"), ("RSA-OAEP-256", "256"))):
        for (key, k), large in (LARGE, True), (SMALL, False):
            c = k.public_key().encrypt(cek, pad)
            if large:
                cases.append((key, Rfc7516.padding(key, alg, c), {"alg": alg}, c))
            else:
                refused(key, Rfc7516.padding(key, alg, c), {"alg": alg}, c)
        print(f"decryptKey {x(without(LARGE[0], 'p', 'q', 'dp', 'dq', 'qi'), *cases[-1][2:], n)} => {x(cek)}")
        print(f"decryptKey {x(LARGE[0] | {'dp': 'AQ', 'q': 'AQ'}, *cases[-1][2:], n)} => {x(cek)}\nencryptKey {x(key, b'', {'alg': alg}, cek, n)} => fail")
    for size, h, crv in (16, "256", "P-256"), (24, "384", "P-384"), (32, "512", "P-521"):
        kek, iv, A = rng.randbytes(size), rng.randbytes(12), f"A{8 * size}"
        cases.append((oct_(kek), b"", {"alg": A + "KW"}, aes_key_wrap(kek, cek)))
        c = AESGCM(kek).encrypt(iv, cek, b"")
        header = {"alg": A + "GCMKW", "iv": b64(iv), "tag": b64(c[-16:])}
        cases.append((oct_(kek), b"", header, c[:-16]))
        for bad in without(header, "iv"), without(header, "tag"), header | {"tag": b64(flip(c[-16:]))}, header | {"tag": b64(c[-16:-1])}, \
                header | {"tag": b64(c[-16:] + b"0")}, header | {"iv": b64(iv + b"0")}, header | {"iv": b64(iv[:-1])}, header | {"iv": 1}:
            refused(oct_(kek), b"", bad, c[:-16], len(bad.get("tag", "")) == 22 and bad.get("iv") == b64(iv) and len(unb64(bad["tag"])) == 16)
        for other in {16, 24, 32} - {size}:
            k = rng.randbytes(other)
            refused(oct_(k), b"", {"alg": A + "KW"}, aes_key_wrap(k, cek))
            c = AESGCM(k).encrypt(iv, cek, b"")
            refused(oct_(k), b"", header | {"tag": b64(c[-16:])}, c[:-16])
        alg, password = f"PBES2-HS{h}+{A}KW", some(200)
        for salt, count in (8, 1), (9, 2), (30, 5), (7, 1), (0, 1):
            salt = rng.randbytes(salt)
            header, value = {"alg": alg, "p2s": b64(salt), "p2c": count}, alg.encode() + bytes(1) + salt
            c = aes_key_wrap(hashlib.pbkdf2_hmac("sha" + h, password, value, count, size), cek)
            print(f"PBES2.salt {x(header, alg)} => {x(value if len(salt) > 7 else None)}")
            cases.append((oct_(password), b"", header, c)) if len(salt) > 7 else refused(oct_(password), b"", header, c)
        header, c = cases[-1][2:]
        for bad in without(header, "p2s"), without(header, "p2c"), *(header | {"p2c": v} for v in (0, -5, 5.0, "5")), header | {"p2s": 1}:
            refused(oct_(password), b"", bad, c)
        (key, k), (epk, e) = EC[crv], ec_key(crv)
        Z, random = e.exchange(ec.ECDH(), k.public_key()), unb64(epk["d"])
        for parties in {}, {"apu": b64(some())}, {"apv": b64(some())}, {"apu": "QQ", "apv": "Qg"}, {"apu": "", "apv": "QQ"}, {"apu": "QQ", "apv": "QQ"}:
            distinct = parties.get("apu", 0) != parties.get("apv", 1)
            header = {"alg": "ECDH-ES", "enc": "a name", "epk": public(epk) | {"kid": "a"}} | parties
            both(key, random, header, b"", concat_kdf(Z, header, "a name", n), distinct, distinct)
            header["alg"] = alg = f"ECDH-ES+{A}KW"
            both(key, random, header, aes_key_wrap(concat_kdf(Z, header, alg, size), cek), cek, distinct, distinct)
        header = without(header, "apv")
        c = aes_key_wrap(concat_kdf(Z, header, alg, size), cek)
        cases.append((key, random, header, c))
        for bad in without(header, "epk"), header | {"epk": epk}, header | {"epk": 1}, header | {"apu": 1}, header | {"apv": "A"}, \
                header | {"epk": public(epk) | {"y": b64(flip(unb64(epk["y"])))}}, header | {"epk": public(epk) | {"kty": "OKP"}}, \
                *(header | {"epk": k} for o in CURVES if o != crv for k in (public(EC[o][0]), public(epk) | {"crv": o})), without(header, "enc") | {"alg": "ECDH-ES"}, \
                header | {"alg": "ECDH-ES", "enc": "\u0141"}:
            refused(key, random, bad, c if bad["alg"] != "ECDH-ES" else b"")
        both(key, flip(random[1:]), header, c, sent=False)
    for key, random, header, c in cases:
        both(public(key), random, header, c, secret=key)
        print(f"substituted {x(key, header)} => 1")
        print(f"decryptKey {x(key, header, flip(c), n)} => fail\ndecryptKey {x(key, header, c, n + 8)} => fail")
        for other in KEYS[:3]:
            if other["kty"] != key["kty"]:
                refused(other, random, header, c)
    both(oct_(cek[::-1]), b"", {"alg": "dir"}, b"", cek[::-1])
    for key, alg in (oct_(cek + b"0"), "dir"), (oct_(cek[1:]), "dir"), (LARGE[0], "dir"), (oct_(cek), "Dir"), (oct_(cek), "HS256"):
        refused(key, b"", {"alg": alg}, b"")
    for L in 1, 128, 256, 257, 512, 2**32 - 1, 2**32:
        print(f"OtherInfo {x({'apu': 'QQ', 'apv': 'QkI'}, 'n', L)} => "
              f"{bits(bytes.fromhex('000000016e0000000141000000024242') + L.to_bytes(4)) if L < 2**32 else 'fail'}")
    Z, info = some(), some()
    print(f"ConcatKDF 300 {bits(info)} {x(Z)} => {bits(b''.join(hashlib.sha256(i.to_bytes(4) + Z + info).digest() for i in (1, 2)))[:301]}")
    print(f"PBES2.password {x('p\u00e4ss')} => {x('p\u00e4ss')}\nPBES2.count {x({'p2c': 1})} => 1\nPBES2.count {x({'p2c': 2**70})} => {2**70}")

def composite(H, mac, enc, tag, IV, A, P, padded=None):
    padded = padded or P + bytes([16 - len(P) % 16]) * (16 - len(P) % 16)
    E = Cipher(algorithms.AES(enc), modes.CBC(IV)).encryptor().update(padded)
    return E, hmac.digest(mac, A + IV + E + (8 * len(A)).to_bytes(8), H)[:tag]

def content():
    A, P = some(), rng.randbytes(rng.choice([0, 1, 15, 16, 17, 40]))
    for size, h in (16, "256"), (24, "384"), (32, "512"):
        K, IV, enc = rng.randbytes(2 * size), rng.randbytes(16), f"A{8 * size}CBC-HS{h}"
        seal = lambda **more: composite("sha" + h, K[:size], K[size:], size, IV, A, P, **more)
        for padded in bytes(16), b"\x11" * 32, b"\1" * 15 + b"\2":
            print(f"decrypt {x(enc, K, IV, A, *seal(padded=padded))} => fail")
        for E in b"", bytes(17):
            print(f"decrypt {x(enc, K, IV, A, E, hmac.digest(K[:size], A + IV + E + (8 * len(A)).to_bytes(8), 'sha' + h)[:size])} => fail")
        c = AESGCM(K[:size]).encrypt(IV[:12], P, A)
        for enc, K, IV, (E, T) in (enc, K, IV, seal()), (f"A{8 * size}GCM", K[:size], IV[:12], (c[:-16], c[-16:])):
            print(f"encrypt {x(enc, K, IV, A, P)} => {x(E, T)}\ndecrypt {x(enc, K, IV, A, E, T)} => {x(P)}")
            for bad in (flip(K[:size]) + K[size:], IV, A, E, T), (K, flip(IV), A, E, T), (K, IV, A + b"0", E, T), (K, IV, A, E + b"0", T), \
                    (K, IV, A, E, flip(T)), (K, IV, A, E, T[:-1]), (K, IV, A, E, T + b"0"), (K, IV, A, E, b""):
                print(f"decrypt {x(enc, *bad)} => fail")
    # Other lengths of key and tag, where decryption compares as many octets as the MAC key has, and a limit on length.
    IV, P = rng.randbytes(16), rng.randbytes(20)
    for mac, tag, n in (20, 64, 43), (64, 20, 43), (64, 64, 43), (20, 20, 44):
        K, A = rng.randbytes(mac + 32), rng.randbytes(n)
        E, T = composite("sha512", K[:mac], K[mac:], 64, IV, A, P)
        print(f"generic {x(228, mac, tag, K, IV, A, P, E, T[:mac])} => {x(E, T[:tag], P) if n == 43 else 'fail fail'}")

print("RecommendedCount 999 => 0\nRecommendedCount 1000 => 1\nRecommendedCount 1001 => 1")
for alg, least in ("PBES2-HS256+A128KW", 16), ("PBES2-HS384+A192KW", None), ("PBES2-HS512+A256KW", 32):
    print(*(f"RecommendedPassword {x(alg, n)} => {int(not least or least <= n <= 128)}" for n in (15, 16, 17, 31, 32, 33, 127, 128, 129)), sep="\n")
for IVs in [], [0], [0, 1], [0, 1, 0]:
    print(f"PermittedIVs {x([bytes([i]) * 12 for i in IVs])} => {int(len(IVs) < 3)}")
    print(*(f"{op} {x([bytes([i]) * 8 for i in IVs])} => {int(len(IVs) < 3)}" for op in ("PermittedEphemeral", "PermittedSalts")), sep="\n")
    print(f"RecommendedKeyMaterial {x([[b'KEK', bytes([i])] for i in IVs])} => {int(len(IVs) < 3)}")
others = dict.fromkeys("kty n e d p q dp dq qi".split(), "")
print(f"RecommendedOthers {x(others)} => 1\nRecommendedOthers {x(others | {'oth': ''})} => 1")
print(*(f"RecommendedOthers {x({m: '' for m in others if m != n})} => 0" for n in "p q dp dq qi".split()), sep="\n")
print(*(f"RecommendedAlg {x(means, dict.fromkeys(n, ''))} => {int(means or 'alg' in n)}" for means in (0, 1) for n in (["k"], ["k", "alg"])), sep="\n")
for names, good in ("kty crv x y", 1), ("y x crv kty", 1), ("kty crv x", 1), ("kty crv x y kid", 0), ("use kty crv x y", 0):
    print(f"RecommendedEpk {x(dict.fromkeys(names.split(), ''))} => {good}")
for header, good in ({}, 1), *(({"apu": b64(bytes(n))}, n == 64) for n in (0, 63, 64, 65)), ({"apu": 1}, 0), ({"apv": ""}, 0), \
        ({"apu": b64(bytes(64)), "apv": "AA"}, 0):
    print(f"RecommendedParties {x(header)} => {int(good)}")
triplet = dict.fromkeys("rdt", "AQ")
for primes in 2, 3, 4:
    print(*(f"PermittedOth {x(primes, {'oth': [triplet] * n})} => {int(primes > 2 and n == primes - 2)}" for n in range(4)), sep="\n")
    print(f"PermittedOth {x(primes, {})} => 1\nPermittedOth {x(primes, {'p': ''})} => {int(primes == 2)}\nPermittedOth {x(primes, {'oth': [1] * (primes - 2)})} => 0")
print(*(f"PermittedUse {x(more, dict.fromkeys(n, ''))} => {int(more or 'oth' not in n)}" for more in (0, 1) for n in (["p"], ["p", "oth"])), sep="\n")
for second, good in (("a", ["enc"]), 1), (("a", ["enc", "alg"]), 0), (("b", ["alg"]), 1), (("a", ["JWK"]), 0):
    print(f"PermittedRegistry 2 {x('a', ['alg', 'JWK'], *second)} => {good}")
print(*(f"PermittedName {x('a' + chr(c))} => {int(c < 128)}" for c in (126, 127, 128)), sep="\n")
for used in 0, 1:
    for locations, good in ([], 0), (["alg"], used), (["enc"], used), (["alg", "enc"], used), (["JWK"], 1 - used), (["alg", "JWK"], 0), \
            (["a"], 1), (["b"], 0):
        print(f"PermittedLocations {x(used, ['a'], locations)} => {good}")
    for word in "Required", "Recommended", "Optional", "Deprecated", "Prohibited", "required", "":
        for sign in "", "+", "-", "*":
            good = word[:1].isupper() and sign != "*" and (not used or word + sign == "Prohibited")
            print(f"PermittedLevel {x(used, word + sign)} => {int(good)}\nPermittedLevel {x(used, '+' + word)} => 0")
for earlier, good in ([], 1), ([[b"a"]], 1), ([[b"a", b"c"], [b"b"]], 0), ([[b"b", b"a"]], 0), ([[b"c"], [b"b"]], 1):
    print(f"RecommendedNewPiece {x(earlier, [b'a', b'b'])} => {good}\nRecommendedNewPiece {x(earlier, [])} => 0")
for size in 128, 192, 256:
    print(*(f"IdealPassword {x(f'PBES2-HS{2 * size}+A{size}KW', size // 8 + d)} => {int(d >= 0)}" for d in (-1, 0, 1)), sep="\n")
# The tables of 3.1, 4.1, 5.1, 6.1 and 7.6.2. A name alone is Optional.
levels = """HS256:Required HS384 HS512 RS256:Recommended RS384 RS512 ES256:Recommended+ ES384 ES512 PS256 PS384 PS512 none
    RSA1_5:Recommended- RSA-OAEP:Recommended+ RSA-OAEP-256 A128KW:Recommended A192KW A256KW:Recommended dir:Recommended
    ECDH-ES:Recommended+ ECDH-ES+A128KW:Recommended ECDH-ES+A192KW ECDH-ES+A256KW:Recommended A128GCMKW A192GCMKW A256GCMKW
    PBES2-HS256+A128KW PBES2-HS384+A192KW PBES2-HS512+A256KW A128CBC-HS256:Required A192CBC-HS384 A256CBC-HS512:Required
    A128GCM:Recommended A192GCM A256GCM:Recommended EC:Recommended+ RSA:Required oct:Required P-256:Recommended+ P-384 P-521""".split()
print(f"requirements => {x(*(' '.join((l + ':Optional').split(':')[:2]) for l in levels))}")
for alg in (l.split(":")[0] for l in levels[13:30]):
    more = "epk apu apv" if "ECDH" in alg else "iv tag" if "GCM" in alg else "p2s p2c" if "PBES2" in alg else ""
    print(f"parameters {x(alg)} => {x(*more.split())}")
print(f"classes => {x('EC crv x y', 'RSA n e', 'EC d', 'RSA d p q dp dq qi oth', 'oct k')}")
shared = oct_(bytes(32))
for acceptable in [], ["none"], ["HS256"], ["HS256", "none"]:
    for alg, good in ("none", b""), ("HS256", hmac.digest(bytes(32), b"M", "sha256")):
        print(f"validateAmong {x(shared, acceptable, alg, b'M', good)} => {int(alg in acceptable)}")
        print(f"validateAmong {x(shared, acceptable, alg, b'M', good + b'0')} => 0")
keys()
signatures()
management()
for _ in range(int(sys.argv[2]) // 4):
    integers()
    content()
