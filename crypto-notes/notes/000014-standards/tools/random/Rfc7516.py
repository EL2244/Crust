#!/usr/bin/env python3
"""Rfc7516.py SEED COUNT: JWE on random inputs. AES-GCM and AES key wrap are from the package cryptography, and DEFLATE
is zlib. Headers and serializations are composed as the text says."""
import json, os, random, sys, zlib
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.keywrap import aes_key_wrap
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "convert"))
from Rfc7515 import b64, text, unb64, x
from Rfc7516 import decrypt, encrypt
from Rfc7518 import concat_kdf
rng = random.Random(int(sys.argv[1]))
some = lambda n=40: rng.randbytes(rng.randrange(n))
oct_ = lambda k: {"kty": "oct", "k": b64(k)}
NAMES = "alg enc zip jku jwk kid x5u x5c x5t x5t#S256 typ cty crit epk apu apv iv tag p2s p2c".split()
GCM, KW, DIR = {"enc": "A128GCM"}, {"alg": "A128KW"}, {"alg": "dir"}
present = lambda **m: {n: v for n, v in m.items() if v}

def make(cek, M, protected, unprotected, recipients, aad=None, iv=None, raw=None):
    """The general syntax as an object. A recipient is its header and its JWE Encrypted Key."""
    encoded, iv = b64(text(protected).encode() if raw is None else raw) if protected is not None else "", iv or rng.randbytes(12)
    sealed = AESGCM(cek).encrypt(iv, M, (encoded + ("" if aad is None else "." + b64(aad))).encode())
    o = {"protected": encoded} if protected is not None else {}
    o |= present(unprotected=unprotected) | {"recipients": [present(header=h, encrypted_key=b64(k)) for h, k in recipients]}
    o |= {"aad": b64(aad)} if aad is not None else {}
    return o | {"iv": b64(iv), "ciphertext": b64(sealed[:-16]), "tag": b64(sealed[-16:])}

def flat(o):
    return {m: w for n, v in o.items() for m, w in (v[0].items() if n == "recipients" else [(n, v)])}

compact = lambda o: ".".join(flat(o).get(n, "") for n in ("protected", "encrypted_key", "iv", "ciphertext", "tag"))
refused = lambda line: line.split("=>")[0] + "=> fail"

def example(alg):
    """The recipient's key, the ephemeral private key, the header and the agreed-upon key."""
    d, e = (ec.derive_private_key(rng.randrange(1, 2**255), ec.SECP256R1()) for _ in "de")
    point = lambda n: {"kty": "EC", "crv": "P-256", "x": b64(n.x.to_bytes(32)), "y": b64(n.y.to_bytes(32))}
    header = GCM | {"alg": alg, "epk": point(e.public_key().public_numbers())}
    return point(d.public_key().public_numbers()) | {"d": b64(d.private_numbers().private_value.to_bytes(32))}, \
        e.private_numbers().private_value.to_bytes(32), header, \
        concat_kdf(e.exchange(ec.ECDH(), d.public_key()), header, "A128GCM" if alg == "ECDH-ES" else alg, 16)

def fixed():
    print(f"JWE.registered => {x(*NAMES)}")
    for n in range(7):
        print(f"Kind.ofSegments {x('a' + '.' * n)} => {x({2: 'JWS', 4: 'JWE'}.get(n))}")
    for o, kind in ({"payload": ""}, "JWS"), ({"ciphertext": ""}, "JWE"), ({"payload": "", "ciphertext": ""}, None), ({"a": 1}, None):
        print(f"Kind.ofMembers {x(o)} => {x(kind)}")
    for alg, kind in ("none", "JWS"), ("HS256", "JWS"), ("dir", "JWE"), ("RSA1_5", "JWE"), ("A128GCM", None), (1, None):
        print(f"Kind.ofAlg {x({'alg': alg})} => {x(kind)}")
    for value, good in ("\x7f", 1), ("a\x80", 0), (1, 0):
        print(f"enc {x({'enc': value})} => {x(value if good else None)}")
    print(f"Kind.ofAlg {x({})} => fail\nKind.ofEnc {x(GCM)} => {x('JWE')}\nKind.ofEnc {x(KW)} => {x('JWS')}")

def messages():
    cek, kek, other, p, aad = rng.randbytes(16), rng.randbytes(16), rng.randbytes(24), some(), some() + b"a"
    key, key2, direct, wrapped = oct_(kek), oct_(other), oct_(cek), aes_key_wrap(kek, cek)
    for header in None, "", "{}":
        for a in None, b"", aad:
            print(f"AAD {x(header, a)} => {x(b64((header or '').encode()) + ('' if a is None else '.' + b64(a)))}")
    one, two = [(None, wrapped)], [(KW, wrapped), ({"alg": "A192KW"}, aes_key_wrap(other, cek))]
    good = [(make(cek, p, GCM | KW, None, one), [key]), (make(cek, p, GCM | DIR, None, [(None, b"")]), [direct]),
            (make(cek, p, GCM, KW, one, aad), [key]), (make(cek, p, None, GCM | KW, one), [key]),
            (make(cek, p, None, None, [(GCM | KW, wrapped)], aad), [key]), (make(cek, p, GCM | KW, None, one, aad), [key]),
            (make(cek, p, GCM | KW, {"a": 1}, one), [key]), (make(cek, p, GCM, None, [(KW, wrapped)]), [key]),
            (make(cek, p, GCM, {"a": 1}, two, aad), [key, key2]), (make(cek, p, GCM, None, [(DIR, b""), two[1]]), [direct, key2]),
            (make(cek, p, GCM | DIR, None, [(None, b"")] * 2), [direct] * 2)]
    for i, (o, keys) in enumerate(good):
        forms = [compact(o) if i < 2 else None, text(o), text(flat(o)) if len(keys) == 1 else None]
        for s, jwe in enumerate(forms):
            line = encrypt(text(o), [(k, b"") for k in keys], p, cek, 1).replace(" 1 ", f" {s} ", 1)
            print(line.split("=>")[0] + f"=> {x(jwe)}")
            if jwe:
                print(*(decrypt(jwe, keys, (p, "1" * len(keys)) if t == s else None, t) for t in range(3)), sep="\n")
                print(*(f"JWE.convert {s} {t} {x(jwe)} => {x(b)}" for t, b in enumerate(forms)), sep="\n")
    o = good[8][0]
    print(decrypt(text(o), [key], (p, "10"), 1), decrypt(text(o), [key2], (p, "01"), 1), decrypt(text(o), [], None, 1), sep="\n")
    # No IV is required, and none is drawn.
    o = {n: v for n, v in make(cek, p, {"enc": "NOIV"}, KW, one, iv=bytes(12)).items() if n != "iv"}
    print(encrypt(text(o), [(key, b"")], p, cek, 1), decrypt(text(o), [key], (p, 1), 1), decrypt(text(o | {"iv": "AA"}), [key], None, 1), sep="\n")
    o = make(cek, p, {"enc": "IV1"}, KW, one, iv=b"a" + bytes(11)) | {"iv": b64(b"a")}
    print(encrypt(text(o), [(key, b"")], p, cek, 1), decrypt(text(o), [key], (p, 1), 1), sep="\n")
    # Compression.
    deflate = (p, zlib.compress(p)[2:-4])
    for z, M in ("DEF", deflate[1]), ("REV", p[::-1]):
        o = make(cek, M, GCM | {"zip": z}, KW, one)
        print(encrypt(text(o), [(key, b"")], p, cek, 1, deflate), decrypt(text(o), [key], (p, 1), 1, deflate=deflate), sep="\n")
    print(decrypt(text(make(cek, deflate[1] + b"0", GCM | {"zip": "DEF"}, KW, one)), [key], None, 1, deflate=deflate))
    # Refused on both sides, or by the producer only.
    Z = {"zip": "DEF"}
    for o, both in [(make(cek, deflate[1], GCM, KW | Z, one), 1), (make(cek, deflate[1], GCM, None, [(KW | Z, wrapped)]), 1),
            (make(cek, p, GCM, KW | Z, one), 1), (make(cek, p, GCM | {"zip": "def"}, KW, one), 1), (make(cek, p, GCM | {"zip": 1}, KW, one), 1),
            (make(cek, p, GCM | KW, KW, one), 1), (make(cek, p, GCM, KW, [(KW, wrapped)]), 1), (make(cek, p, GCM | KW, None, [(KW, wrapped)]), 1),
            (make(cek, p, KW, None, one), 1), (make(cek, p, KW | {"enc": "A128KW"}, None, one), 1), (make(cek, p, KW | {"enc": 1}, None, one), 1),
            (make(cek, p, GCM | KW, None, one, iv=bytes(13)), 1), (make(cek, p, {}, GCM | KW, one), 1),
            (make(cek, p, GCM | KW | {"crit": ["enc"]}, None, one), 0), (make(cek, p, GCM | KW | {"exp": 1}, {"crit": ["exp"]}, one), 0),
            (make(cek, p, GCM | KW | {"exp": 1}, None, [({"crit": ["exp"]}, wrapped)]), 0)]:
        print(refused(encrypt(text(o), [(key, b"")], p, cek, 1, deflate)))
        print(decrypt(text(o), [key], None if both else (p, 1), 1, deflate=deflate, understood=["exp"]))
        print(decrypt(text(o), [key], None, 1, deflate=deflate, understood=["exp"], strict=True))
    o = make(cek, p, GCM | KW | {"crit": ["exp"]}, None, [({"exp": 1}, wrapped)])
    print(encrypt(text(o), [(key, b"")], p, cek, 1), decrypt(text(o), [key], None, 1),
          decrypt(text(o), [key], (p, 1), 1, understood=["exp"], strict=True), sep="\n")
    # The recipients differ in "enc" or in the CEK, the random values fail, or there is no recipient.
    o = make(cek, p, None, KW, [(GCM, wrapped), ({"enc": "A256GCM"}, wrapped), (GCM, wrapped)])
    print(refused(encrypt(text(o), [(key, b"")] * 3, p, cek, 1)), decrypt(text(o), [key], None, 1), sep="\n")
    # A fault in the header of another recipient makes the JWE invalid, and an algorithm or key that is not known does not.
    for header, want in (GCM | KW, None), (KW | Z, None), ({"alg": "A"}, (p, "10")), ({"a": 1}, (p, "10")), (DIR, (p, "10")):
        print(decrypt(text(make(cek, p, GCM, None, [(KW, wrapped), (header, wrapped)])), [key], want, 1))
    o = make(cek, p, GCM | KW | {"crit": ["exp"]}, None, [({"exp": 1}, wrapped), ({"exp": None}, wrapped)])
    print(decrypt(text(o), [key], None, 1, understood=["exp"]))
    print(decrypt(text(make(cek, p, None, KW, [(GCM, wrapped), (None, wrapped)])), [key], None, 1))
    o = make(cek, p, GCM, None, [(KW, wrapped), (KW, wrapped), (DIR, b"")])
    print(refused(encrypt(text(o), [(key, b"")] * 3, p, cek, 1)), decrypt(text(o), [key], (p, "110"), 1), sep="\n")
    print(refused(encrypt(compact(good[0][0]), [(key, b"")], p, cek + b"0")), encrypt(compact(good[1][0]), [(direct, b"")], p, b""), sep="\n")
    o = make(cek, p, GCM | KW, None, [])
    print(refused(encrypt(text(o), [], p, cek, 1)), decrypt(text(o), [key], None, 1), sep="\n")
    print(f"JWE.encrypt {x(0, b'', b'', GCM, {}, 1, {}, key, b'', b'', p, cek, bytes(12))} => fail")
    print(f"JWE.encrypt {x(1, b'', b'', '[]', GCM | KW, 1, {}, key, b'', b'', p, cek, bytes(12))} => fail")
    # The key cannot be determined, and a CEK is substituted.
    for o in make(cek, p, GCM | KW, None, [(None, wrapped[::-1])]), make(cek, p, GCM | KW, None, [(None, aes_key_wrap(kek, cek + cek))]):
        print(decrypt(compact(o), [key], None), decrypt(compact(o), [key], (p, 1), substitute=cek),
              decrypt(compact(o), [key], None, substitute=kek), sep="\n")
    print(decrypt(compact(good[0][0]), [key], (p, 1), substitute=kek))
    o = make(cek, p, GCM | KW, None, [(None, wrapped[::-1])] * 2)
    print(decrypt(text(o), [key], (p, "01"), 1, substitute=kek + cek), decrypt(text(o), [key], (p, "10"), 1, substitute=cek + kek), sep="\n")
    print(decrypt(compact(make(cek, p, GCM | DIR, None, one)), [direct], None, substitute=cek))
    print(decrypt(compact(good[1][0]), [key2], None, substitute=cek))
    for alg, epk_ok, encrypted, want in ("ECDH-ES", 1, b"", 1), ("ECDH-ES", 1, b"0", 0), ("ECDH-ES", 0, b"", 0), \
            ("ECDH-ES+A128KW", 1, None, 1), ("ECDH-ES+A128KW", 1, b"", 2), ("ECDH-ES+A128KW", 0, None, 0):
        bob, ephemeral, header, agreed = example(alg)
        K = agreed if alg == "ECDH-ES" else cek
        o = make(K, p, header if epk_ok else header | {"epk": {}}, None, [(None, aes_key_wrap(agreed, cek) if encrypted is None else encrypted)])
        print(decrypt(compact(o), [bob], (p, 1) if want == 1 else None), decrypt(compact(o), [bob], (p, 1) if want else None, substitute=K), sep="\n")
        if want != 2 and encrypted != b"0":
            line = encrypt(compact(o), [(bob, ephemeral)], p, cek)
            print(line if want else refused(line))
    print(refused(encrypt(compact(make(cek, p, header, None, one)), [(bob, ephemeral)], p, b"")))
    # The representation. A member with an empty value has to be absent.
    o = good[2][0]
    r = o["recipients"][0]
    for fine in o | {"more": 1, "header": 1}, o | {"recipients": [r | {"more": 1}]}:
        print(decrypt(text(fine), [key], (p, 1), 1))
    for bad in make(cek, p, GCM, KW, one, b""), good[0][0] | {"unprotected": {}}, good[0][0] | {"aad": ""}, \
            o | {"recipients": [r | {"header": {}}]}, good[1][0] | {"recipients": [{"encrypted_key": ""}]}:
        print(decrypt(text(bad), [key, direct], None, 1))
    for bad in [*(o | {n: 1} for n in o), *(o | {n: o[n] + "="} for n in ("protected", "aad", "iv", "ciphertext", "tag")),
                *({m: v for m, v in o.items() if m != n} for n in o), o | {"recipients": [r, 1]}, o | {"recipients": [r, {"header": 1}]},
                o | {"recipients": [r, {"encrypted_key": 1}]}, o | {"recipients": [r, {"encrypted_key": "A"}]},
                make(cek, p, GCM, GCM | KW, one, raw=b""), make(cek, p, GCM, GCM | KW, one, raw=b"[]"),
                make(cek, p, GCM, GCM | KW, one, raw=b'{"a":"\xff"}'), make(cek, p, GCM, GCM | KW, one, raw=b'{"a":1,"a":1}')]:
        print(decrypt(text(bad), [key], None, 1))
    print(decrypt(text(flat(o) | {"recipients": [r]}), [key], None, 2), decrypt(text(o).replace('"encr', '"a":1,"a":1,"encr'), [key], None, 1), sep="\n")
    empty = {"recipients": [{}], "ciphertext": ""}
    print(*(f"JWE.convert 1 1 {x(empty | {n: ''})} => fail" for n in ("iv", "tag", "aad")), sep="\n")
    print(f"JWE.convert 1 1 {x(empty)} => {x(empty)}\nJWE.convert 0 2 {x('....')} => {x({'protected': '', 'ciphertext': ''})}")
    print(f"JWE.convert 1 1 {x({'recipients': [{}]})} => fail\nJWE.convert 0 0 {x('.....')} => fail\nJWE.convert 0 0 {x('...')} => fail")

print(f"JWE.mustUnderstand => {x('alg', 'enc', 'zip', 'crit')}")
for uri in 0, 1:
    print(*(f"PermittedEnc {x(uri, h)} => {good}" for h, good in (({"enc": "a"}, 1), ({"enc": "a:b"}, uri), ({"enc": 1}, 0), ({}, 0))), sep="\n")
print("effectiveSecurity 128 256 => 128\neffectiveSecurity 192 112 => 112")
for wrap in 128, 192, 256:
    for content in 128, 192, 256:
        for alg in f"A{wrap}KW", f"ECDH-ES+A{wrap}KW", f"PBES2-HS{2 * wrap}+A{wrap}KW":
            print(f"RecommendedSizes {x(alg, f'A{content}GCM')} => {int(wrap == content)}")
        print(f"RecommendedSizes {x(f'A{wrap}KW', f'A{content}CBC-HS{2 * content}')} => 1")
        print(*(f"RecommendedSizes {x(alg, f'A{content}GCM')} => 1" for alg in (f"A{wrap}GCMKW", f"X{wrap}KW")), sep="\n")
fixed()
for _ in range(min(2, int(sys.argv[2]))):
    messages()
