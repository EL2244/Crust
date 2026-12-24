#!/usr/bin/env python3
"""cryptol.py SPECS FILE…: runs the lines of vector files whose operation the Cryptol specifications in SPECS have.
An operation gives a module and an expression, which has to be True. The module is one of theirs, an instance of
one ("= …") or a list of imports. Where the line expects a
refusal, a type error or a run-time error counts as one. MOST (40) lines of each operation are run, and fewer of the slow ones."""
import collections, concurrent.futures, os, re, subprocess, sys, tempfile
specs, *files = sys.argv[1:]
H, S, A = "Primitive::Keyless::Hash::", "Primitive::Symmetric::", "Primitive::Asymmetric::"
C = S + "Cipher::"
OPS = {}

def need(c):
    if not c:
        raise KeyError

def size(v):
    need(v[0] in "xb")
    return (len(v) - 1) * (4 if v[0] == "x" else 1)

def word(v, n=None):
    """The string v, or its first n bits if they are whole bytes, as a word."""
    if n is not None:
        need(v[0] == "x" and int(n) % 8 == 0)
        v = v[:1 + int(n) // 4]
    return "0" + v if size(v) else "(zero : [0])"

def octets(v, n=None):
    need(v[0] == "x")
    return f"(split`{{each=8}} {word(v, n)})"

parts = lambda v, n: f"(split`{{each={n}}} {word(v)})"
strings = lambda v: f"(split`{{each=32}} {octets(v)})"
truth = lambda v: {"1": "True", "b1": "True", "0": "False", "b0": "False"}[v]
some = lambda v, f=word: "None" if v == "fail" else f"Some {f(v)}"
number = lambda v, bits: f"({int(v)} : [{bits}])"
cut = lambda v, i, j=None: need(v[0] == "x") or "x" + v[1:][2 * i:j and 2 * j]

def op(*names):
    def add(f):
        for name in names:
            OPS.setdefault(name, []).append(f)
    return add

def each(names, f):
    """An operation for each name, which f takes first."""
    for name, x in names.items():
        op(name)(lambda *a, x=x: f(x, *a))

# Hash functions, with their block and digest lengths in bytes.
HASH = {"SHA-1": ("SHA1::Specification", 64, 20)}
HASH |= {f"SHA-{k}": (f"SHA2::Instantiations::SHA{k.replace('/', '_')}", 64 if k in ("224", "256") else 128, int(k[-3:]) // 8)
         for k in "224 256 384 512 512/224 512/256".split()}
HASH |= {f"SHA3-{k}": (f"SHA3::Instantiations::SHA3_{k}", 200 - k // 4, k // 8) for k in (224, 256, 384, 512)}
named = lambda prefix: {prefix + h: h for h in HASH}
hashing = lambda h: f"import {H}{HASH[h][0]} as Hash\n"
each(named(""), lambda h, m, n, d: (hashing(h), f"Hash::hash {word(m, n)} == {word(d)}"))
each({"SHAKE128": 128, "SHAKE256": 256},
     lambda k, m, n, d, o: (f"import {H}SHA3::Instantiations::SHAKE{k}", f"xof {word(m, n)} == {word(o, d)}"))
for x, most in ("b", 64), ("s", 32):  # without a key, and with the longest digest
    blake = lambda m, d, *, x=x: (f"import {H}Blake2{x}", f"blake2{x} {octets(m)} == {word(d)}")
    op(f"id-blake2{x}{8 * most}")(blake)
    op(f"BLAKE2{x}")(lambda nn, k, m, d, *, blake=blake, most=most: need(int(nn) == most and k == "x") or blake(m, d))

SHA12 = ("SHA-1", "SHA-256", "SHA-384", "SHA-512")
ready = lambda h: f"import {S}MAC::HMAC::Instantiations::HMAC_{h.replace('-', '')}"
each({"HMAC-" + h: h for h in SHA12}, lambda h, k, m, t: (ready(h), f"hmac {octets(k)} {octets(m)} == {octets(t)}"))
each({"MAC-" + h: h for h in SHA12}, lambda h, k, n, m, l, _, t:
     (ready(h), f"take (hmac {octets(k, n)} {octets(m, l)}) == {octets(t)}"))
KDF = f"import {S}KDF::HKDF256"
op("HKDF-Extract-SHA-256")(lambda s, k, p: (KDF, f"HKDF_Extract {octets(s)} {octets(k)} == {octets(p)}"))
op("HKDF-Expand-SHA-256")(lambda p, i, _, o: (KDF, f"HKDF_Expand {octets(p)} {octets(i)} == {octets(o)}"))
op("HKDF-SHA-256")(lambda s, k, i, _, o: (KDF, f"HKDF_Expand (HKDF_Extract {octets(s)} {octets(k)}) {octets(i)} == {octets(o)}"))

# AES and its modes, each over the cipher for the length of the key.
def aes(k):
    need(size(k) in (128, 192, 256))
    return f"{C}Block::AES::Instantiations::AES{size(k)}"

mode = lambda name, k: f"= {C}{name} {{ {aes(k)} }}"
ways = lambda name: {f"{name}-Encryption": "encrypt", f"{name}-Decryption": "decrypt"}
each(ways("ECB") | {f"AES-{k}": "encrypt" for k in (128, 192, 256)} | {f"INVAES-{k}": "decrypt" for k in (128, 192, 256)},
     lambda f, k, x, y: (f"import {aes(k)}", f"map ({f} {word(k)}) {parts(x, 128)} == {parts(y, 128)}"))
each(ways("CBC"), lambda f, k, iv, x, y:
     (mode("Block::Modes::CBC", k), f"{f} {word(k)} {word(iv)} {parts(x, 128)} == {parts(y, 128)}"))
each(ways("CFB"), lambda f, k, s, iv, x, y:
     (mode("Block::Modes::CFB", k), f"{f} {word(k)} {word(iv)} {parts(x, s)} == {parts(y, s)}"))
each(ways("OFB"), lambda f, k, iv, x, y:
     (mode("Block::Modes::OFB", k), f"OFB{f.title()} {word(k)} {word(iv)} {word(x)} == {word(y)}"))

def ctr(f, k, m, t, x, y):  # theirs counts on all 128 bits and takes whole blocks
    n = -(-size(x) // 128)
    need(m == "128" or int(t[1:], 16) % 2 ** int(m) + n <= 2 ** int(m))
    return mode("Block::Modes::CTR", k), f"take (join ({f}`{{{n}}} {word(k)} {word(t)} (split ({word(x)} # zero)))) == {word(y)}"
each(ways("CTR"), ctr)

def wrap(d, k):  # d is 1 if the designated function is the inverse cipher
    turned = (f"import {aes(k)} as A\nsubmodule Turned where\n  type KeySize = A::KeySize\n  type BlockSize = 128\n"
              f"  encrypt = A::decrypt\n  decrypt = A::encrypt\nimport {C}Block::Modes::AESKeyWrap {{ submodule Turned }}")
    return turned if d == "1" else mode("Block::Modes::AESKeyWrap", k)

def unwrap_padded(d, k, c, p):  # theirs is told the length of the plaintext
    most = size(c) // 8 - 8
    need(p != "fail" or most >= 8 and size(c) % 64 == 0)
    lengths = range(most - 7, most + 1) if p == "fail" else [size(p) // 8]
    return wrap(d, k), " /\\ ".join(f"KWP_AD`{{m={m}}} {word(k)} {word(c)} == {some(p)}" for m in lengths)

for nist, rfc, f in (("KW-AE", "wrap", lambda d, k, p, c: (wrap(d, k), f"KW_AE {word(k)} {word(p)} == {word(c)}")),
                     ("KW-AD", "unwrap", lambda d, k, c, p: (wrap(d, k), f"KW_AD {word(k)} {word(c)} == {some(p)}")),
                     ("KWP-AE", "extendedWrap", lambda d, k, p, c: (wrap(d, k), f"KWP_AE {word(k)} {word(p)} == {word(c)}")),
                     ("KWP-AD", "extendedUnwrap", unwrap_padded)):
    op(nist)(f)
    op(rfc)(lambda k, x, y, *, f=f: f("0", k, x, y))

gcm = lambda k: mode("Authenticated::GCM::Specification", k)
seal = lambda k, t, iv, p, a, c, tag: (gcm(k), f"GCM_AE {word(k)} {word(iv)} {word(p)} {word(a)} == ({word(c)}, {word(tag)})")
unseal = lambda k, t, iv, c, a, tag, p: need(size(tag) == int(t)) or (
    gcm(k), f"GCM_AD {word(k)} {word(iv)} {word(c)} {word(a)} {word(tag)} == {some(p)}")
op("GCM-AE")(seal)
op("GCM-AD")(unseal)
op("GMAC")(lambda k, t, iv, a, tag: seal(k, t, iv, "x", a, "x", tag))
op("GMAC-verify")(lambda k, t, iv, a, tag, v: unseal(k, t, iv, "x", a, tag, "x" if v == "b1" else "fail"))
op("GHASH")(lambda h, x, y: (gcm(h), f"GHASH {word(h)} {word(x)} == {word(y)}"))
op("GCTR")(lambda k, icb, x, y: (gcm(k), f"GCTR (C::encrypt {word(k)}) {word(icb)} {word(x)} == {word(y)}"))

SIV = f"import {C}Authenticated::SIV_rfc5297"  # AES-128 and one string of associated data
cmac = lambda k, m, t, v="1": need(size(k) == 128) or (SIV, f"(take (aesCMAC {word(k)} {word(m)}) == {word(t)}) == {truth(v)}")
op("CMAC", "AES-CMAC")(lambda k, m, _, t: cmac(k, m, t))
op("siv-CMAC")(cmac)
op("Verify_MAC")(lambda k, m, t, v: need(size(t) == 128) or cmac(k, m, t, v))
op("VER")(lambda k, n, m, t, v: need(size(t) == int(n)) or cmac(k, m, t, v))
op("S2V")(lambda k, a, p, v: (SIV, f"S2V {word(k)} {word(a)} {word(p)} == {word(v)}"))
op("SIV-ENCRYPT")(lambda k, p, a, c: need(size(k) == 256) or (SIV, f"sivEncrypt {word(k)} {word(a)} {word(p)} == {word(c)}"))
op("SIV-DECRYPT")(lambda k, c, a, p: need(size(k) == 256) or (SIV, f"sivDecrypt {word(k)} {word(a)} {word(c)}".join(
    ("(", ").0 == False") if p == "fail" else ("", f" == (True, {word(p)})"))))

siv = lambda k, a: f"import {C}Authenticated::AES_GCM_SIV where\n  type KeySize = {size(k)}\n  type AAD = {size(a)}"
gcm_siv = lambda k, n, p, a, c: (siv(k, a), f"aes_gcm_siv {{key = {word(k)}, nonce = {word(n)}, aad = {word(a)}, msg = {word(p)}}} == {word(c)}")
op("gcm-siv-encrypt")(gcm_siv)
op("POLYVAL")(lambda h, x, y: (siv(h, "x"), f"byteSwap (polyvalFrom (byteSwap {word(h)}) (map byteSwap {parts(x, 128)}) zero) == {word(y)}"))

def aegis(kind, k, d, call):
    name = {"128": "128L", "256": "256"}[k] if d == "0" else k + "X"
    f, rest = call.split(" ", 1)
    return f"import {C}Authenticated::AEGIS::Specs::{kind.replace('%', name)}", f.replace("%", name) + (f"`{{D={d}}} " if d != "0" else " ") + rest

encrypt = lambda k, d, t, m, a, key, n, c, tag: aegis(
    "AEGIS%", k, d, f"EncryptTag{t} {octets(m)} {octets(a)} {word(key)} {word(n)} == ({octets(c)}, {word(tag)})")
def decrypt(k, d, t, c, tag, a, key, n, m):
    head, call = aegis("AEGIS%", k, d, f"DecryptTag{t} {octets(c)} {word(tag)} {octets(a)} {word(key)} {word(n)}")
    return head + "\noption r = case r of\n  Ok m -> Some m\n  Err _ -> None", f"option ({call}) == {some(m, octets)}"
op("aegis-Encrypt")(encrypt)
op("aegis-Decrypt")(decrypt)
op("aegis-Mac")(lambda k, d, t, m, key, n, tag: aegis("AEGISMAC%", k, d, f"MacTag{t} {octets(m)} {word(key)} {word(n)} == {word(tag)}"))
op("aegis-Stream")(lambda k, d, _, key, n, o: aegis("Stream", k, d, f"Stream% {word(key)} {word(n)} == {word(o)}"))
op("aegis-AESRound")(lambda x, k, y: (f"import {C}Authenticated::AEGIS::Specs::Common", f"AESRound {word(x)} {word(k)} == {word(y)}"))

CHACHA = f"import {C}Authenticated::ChaChaPolyCryptolIETF"
op("chacha20")(lambda k, i, n, p, c: (CHACHA, f"ChaCha20Encrypt {word(k)} {i} {word(n)} {octets(p)} == {octets(c)}"),)
op("chacha-block")(lambda k, i, n, b: (f"import {C}Stream::chacha20", f"stream {octets(k)} {i} {octets(n)} == {octets(b)}"))
op("poly1305")(lambda k, m, t: (CHACHA, f"Poly1305 {word(k)} {octets(m)} == {octets(t)}"))

# The Salsa20/8 core of RFC 7914 is four of their double rounds, with the input added.
SALSA = f"import {C}Stream::Salsa20"
core = lambda x: f"({x} + iterate doubleround {x} @ 4)"
words = lambda v: "[" + ", ".join(number(x, 32) for x in v) + "]"
op("core")(lambda *v: (SALSA, f"{core(words(v[:16]))} == {words(v[16:])}"))
op("Salsa")(lambda x, y: (SALSA, f"join (map littleendian' {core(f'(map littleendian (split {octets(x)}))')}) == {octets(y)}"))

# The interface of RFC 5116, by the numbers of its registry. Their GCM takes any nonce, so other lengths are passed over.
AEGIS = {32: ("128", "0"), 33: ("256", "0"), 34: ("128", "2"), 35: ("128", "4"), 36: ("256", "2"), 37: ("256", "4")}
@op("aead-encrypt")
def _(i, k, n, p, a, c):
    t, l = 128 + int(i) // 100 * 128, size(p) // 8
    if i in ("1", "2"):
        return need(size(n) == 96) or seal(k, t, n, p, a, cut(c, 0, l) if l else "x", cut(c, l))
    if i == "29":
        return CHACHA, f"AEAD_CHACHA20_POLY1305 {word(k)} {word(n)} {octets(p)} {octets(a)} == {octets(c)}"
    if i in ("30", "31"):
        return gcm_siv(k, n, p, a, c)
    return encrypt(*AEGIS[int(i) % 100], t, p, a, k, n, cut(c, 0, l) if l else "x", cut(c, l))

@op("aead-decrypt")
def _(i, k, n, a, c, p):
    t = 128 + int(i) // 100 * 128
    need(size(c) >= t and size(n))
    c, tag = cut(c, 0, -t // 8), cut(c, -t // 8)
    if i in ("1", "2"):
        return need(size(n) == 96) or unseal(k, t, n, c, a, tag, p)
    if i == "29":
        return CHACHA, f"AEAD_CHACHA20_POLY1305_DECRYPT {word(k)} {word(n)} {octets(c + tag[1:])} {octets(a)} == {some(p, octets)}"
    return decrypt(*AEGIS[int(i) % 100], t, c, tag, a, k, n, p)

# CTR_DRBG with AES-256, no derivation function, a counter of 128 bits and no additional input to generate.
DRBG = "import Primitive::Keyless::Generator::DRBG"
state = lambda v, k: f"{{bytes_used = 0, ctx = {{key = {word(k)}}}, v = {word(v)}}}"
op("CTR-update")(lambda e, c, x, k, v, k2, v2: need((e, c) == ("256", "128")) or (
    DRBG, f"(\\s -> (s.ctx.key, s.v)) (drbg_update {word(x)} {state(v, k)}) == ({word(k2)}, {word(v2)})"))
def drbg(args, want):
    """The commands of the operation DRBG-CTR, up to the first that theirs lacks. Four numbers among the results show that a command drew entropy."""
    need(args[:2] == ["256", "128"] and not {"-1", "-2", "fail"} & set(want))
    args, queue, steps, tests = args[11:], [], [], []
    while args:
        if args[0][0] == "x":
            queue.append(args.pop(0))
            continue
        (c, *a), drew, s = args[:{"1": 5, "2": 4, "3": 6, "4": 6}[args[0]]], want[0] in ("112", "128", "192", "256"), f"s{len(steps)}"
        args, out, want = args[len(a) + 1:], want[4 * drew], want[4 * drew + 1:]
        if not (drew or c in "34" and a[-1] == "x"):
            break
        fresh = drew and (f"(drbg_instantiate {word(queue.pop(0))} {word(a[-1])})" if c == "1" else
                          f"(drbg_reseed {s} {word(queue.pop(0))} {word(a[-1])})")
        steps.append(f"s{len(steps) + 1} = {fresh}" if c in "12" else
                     f"(o{len(steps)}, s{len(steps) + 1}) = drbg_generate`{{n={a[1]}, blocks={-(-int(a[1]) // 128)}}} {fresh or s} zero False")
        tests += [f"o{len(steps) - 1} == {word(out)}"] if c == "3" else []
    need(tests)
    return DRBG, " /\\ ".join(tests) + " where " + "; ".join(steps)

# Curves. A number outside the range of its type is passed over.
op("X25519")(lambda k, u, r: ("import Common::EC::Curve25519", f"X25519 {octets(k)} {octets(u)} == {octets(r)}"))
curve = lambda c: f"Common::EC::PrimeField::Instantiations::P{c}"
curves = lambda prefix: {f"{prefix}-P-{c}": c for c in (192, 224, 256, 384, 521)}
num = lambda v: int(v[1:], 16) if v[0] == "x" else int(v)
point = lambda x, y=None: "EC::Infinity" if x == "fail" else f"(EC::Affine {num(x)} {num(y)})"
ecdh = lambda c: f"import {curve(c)} as EC\nimport {A}KEM::ECDH::Specification {{ EC = {curve(c)} }}"
ecdsa = lambda c, h: need(h != "SHA-1") or (  # whose module lacks their interface of hash functions
    f"import {curve(c)} as EC\nimport {A}Signature::ECDSA::UnconstrainedSpec "
    f"{{ EC = {curve(c)}, Hash = {H}{HASH[h][0]} }}")
sign = lambda c, h, m, d, k, r, s: (ecdsa(c, h), f"sign (join {octets(m)}) {d} {k} == Some ({r}, {s})")
verify = lambda c, h, m, r, s, x, y, v: need("-" not in r + s) or (
    ecdsa(c, h), f"verify (join {octets(m)}) ({r}, {s}) {point(x, y)} == {truth(v)}")
def encoded(c, d, q, z):
    n = -(-c // 8)
    need(q[:3] == "x04" and size(q) == 16 * n + 8 and z != "fail")
    return ecdh(c), f"ECC_CDH {num(d)} {point(cut(q, 1, n + 1), cut(q, n + 1))} == Some {octets(z)}"

each(curves("public"), lambda c, d, *q: (f"import {curve(c)} as EC", f"EC::scmul (fromZ ({d} : Z EC::n)) EC::G == {point(*q)}"))
each(curves("curve"), lambda c, p, h, n, _, a, b, *g: (f"import {curve(c)} as EC",
     f"(`EC::q, EC::h, `EC::n, EC::G) == ({p}, {h}, {n}, {point(*g)})"))
each(curves("keypair"), lambda c, d, _, *q: (ecdsa(c, "SHA-256"), f"publicKey {d} == {point(*q)}"))
each(curves("validate"), lambda c, *a: need(len(a) < 5 and {*a[-2:]} <= {*"01"}) or (ecdh(c), f"(verifyingKeyPartiallyValid "
     f"{point(*a[:-2])}, verifyingKeyFullyValid {point(*a[:-2])}) == ({truth(a[-2])}, {truth(a[-1])})"))
each(curves("valid"), lambda c, x, y, v: (ecdh(c), f"verifyingKeyFullyValid {point(x, y)} == {truth(v)}"))
each(curves("cdh") | curves("CDH"), lambda c, d, x, y, z: (ecdh(c), f"ECC_CDH {num(d)} {point(x, y)} == {some(z, octets)}"))
each(curves("dh"), lambda c, d, x, y, _, z: (ecdh(c), f"ECC_CDH {d} {point(x, y)} == Some (split {number(z, -c // 8 * -8)})"))
each(curves("dh-encoded"), encoded)
each(curves("encoded"), lambda c, _, d, q, kind, l, what, z: need(kind == what == "0") or encoded(c, d, q, z))
SEC1 = list(HASH)  # in the order of the operations of SEC 1
each(curves("sign"), lambda c, h, d, m, least, k, r, s: need(least == "0") or sign(c, SEC1[int(h)], m, d, k, r, s))
each(curves("verify"), lambda c, h, x, y, m, r, s, v: verify(c, SEC1[int(h)], m, r, s, x, y, v))
for h in HASH:
    each(curves(f"ECDSA-sign-{h}"), lambda c, m, d, _, k, r, s, *, h=h: sign(c, h, m, d, k, r, s))
    each(curves(f"ECDSA-verify-{h}"), lambda c, *a, h=h: verify(c, h, *a))
    each({f"{n}-{h}": c for n, c in curves("plain").items()}, lambda c, d, m, k, r, s, *, h=h: sign(c, h, m, d, k, r, s))
    each({f"{n}-{h}": c for n, c in curves("sign").items()}, lambda c, d, m, k, r, s, *, h=h: sign(c, h, m, d, k, r, s))

# RSA with a key of two numbers. PSS has a salt as long as the digest and an encoded message of 8 emLen - 1 bits.
bits = lambda n: -int(n).bit_length() // 8 * -8
pair = lambda n, e: f"({number(n, bits(n))}, {e})"
each({f: f for f in ("RSAEP", "RSADP", "RSASP1", "RSAVP1")}, lambda f, x, n, e, y:
     (f"import {A}Cipher::RSA\nimport {A}Signature::RSA", f"{f} ({pair(n, e)}, {x}) == {0 if y == 'fail' else y}"))
pss = lambda h: (f"{hashing(h)}import {A}Cipher::RSA\nimport {A}Signature::RSA\nimport {A}Signature::RSA_PSS as PSS where\n"
                 f"  type hLen = {HASH[h][2]}\n  hash m = Hash::hash (join m)\n  type MessageUpperBound = 60")
both = lambda prefix: {f"{prefix}-MGF1-{h}-{h}": h for h in HASH}
salted = lambda h, l, n: need(int(l) == HASH[h][2] and int(n) % 8 == 7)
hashed = lambda m: f"(split (Hash::hash {word(m)}))"
each(named("MGF1-"), lambda h, x, _, y: (pss(h), f"PSS::MGF1 {octets(x)} == {octets(y)}"))
each(both("EMSA-PSS-ENCODE"), lambda h, l, m, n, s, em: salted(h, l, n) or (
    pss(h), f"PSS::PSS_mgf1_encode {hashed(m)} {octets(s)} == {octets(em)}"))
each(both("EMSA-PSS-VERIFY"), lambda h, l, m, n, em, v: salted(h, l, n) or (
    pss(h), f"PSS::PSS_mgf1_verify {hashed(m)} {octets(em)} == {truth(v)}"))
each(both("RSASSA-PSS-SIGN"), lambda h, l, m, s, n, d, sig: salted(h, l, int(n).bit_length() - 1) or (
    pss(h), f"RSASP1 ({pair(n, d)}, join (PSS::PSS_mgf1_encode {hashed(m)} {octets(s)})) == {word(sig)}"))
each(both("RSASSA-PSS-VERIFY"), lambda h, l, m, sig, n, e, v: salted(h, l, int(n).bit_length() - 1) or need(
    size(sig) == bits(n) and int(sig[1:], 16) < int(n)) or (
    pss(h), f"PSS::PSS_mgf1_verify {hashed(m)} (split (RSAVP1 ({pair(n, e)}, {word(sig)}))) == {truth(v)}"))
for way in "sign", "verify":
    each(named(f"PSS-{way}-"), lambda h, mgf, *a, way=way: need(mgf == "0") or OPS[f"RSASSA-PSS-{way.upper()}-MGF1-{h}-{h}"][0](*a))

# WOTS+, and the hash functions and L-trees of XMSS-SHA2_10_256.
XMSS, WOTS = f"import {A}Signature::XMSS::Instantiations::XMSS_SHA2_10_256", f"import {A}Signature::WOTS::Instantiations::WOTSP_SHA2_256"
xmss = lambda head, name, f: op(name)(lambda k, w, *a: need((k, w) == ("1", "16")) or (head, f(*a)))
for head, name in (WOTS, "F"), (WOTS, "PRF"), (XMSS, "H"), (XMSS, "H_msg"), (XMSS, "RAND_HASH"):
    xmss(head, name, lambda *a, f=name: f"{f} {' '.join(map(octets, a[:-1]))} == {octets(a[-1])}")
for head, names in (WOTS, "Chain Hash"), (XMSS, "OTS LTree"):
    each({f"set{n}Address": (head, f"set{n}Address") for n in names.split()}, lambda f, a, i, b: (f[0], f"{f[1]} {octets(a)} {i} == {octets(b)}"))
each({f: f for f in ("setKeyAndMask", "setTreeHeight", "setTreeIndex")}, lambda f, a, i, b: (XMSS, f"{f} {octets(a)} {i} == {octets(b)}"))
xmss(WOTS, "chain", lambda x, i, s, seed, a, y: f"chain {octets(x)} {i} {s} {octets(seed)} {octets(a)} == {octets(y)}")
xmss(XMSS, "ltree", lambda pk, seed, a, y: f"ltree {strings(pk)} {octets(seed)} {octets(a)} == {octets(y)}")
xmss(WOTS, "WOTS", lambda s, m, seed, a, pk, sig: f"(genPK sk {octets(seed)} {octets(a)}, sign {octets(m)} sk {octets(a)} {octets(seed)})"
     f" == ({strings(pk)}, {strings(sig)}) where sk = [PRF {octets(s)} (split i) | i <- [0 .. 66]]")
xmss(WOTS, "WOTS.verify", lambda m, sig, pk, a, seed, v:
     f"(pkFromSig {octets(m)} {strings(sig)} {octets(a)} {octets(seed)} == {strings(pk)}) == {truth(v)}")

for k in (512, 768, 1024):
    m = f"import {A}KEM::ML_KEM::Instantiations::ML_KEM{k}"
    for f in ("KeyGen", "Encaps"):
        op(f"ML-KEM-{k}.{f}_internal")(lambda a, b, x, y, *, f=f, m=m: (m, f"{f}_internal {octets(a)} {octets(b)} == ({octets(x)}, {octets(y)})"))
    op(f"ML-KEM-{k}.Decaps_internal")(lambda a, b, x, *, m=m: (m, f"Decaps_internal {octets(a)} {octets(b)} == {octets(x)}"))

# Their messages have the most significant bit of each byte first.
turned = lambda m: word("b" + "".join(m[i:i + 8][::-1] for i in range(1, len(m), 8)))
for k in (44, 65, 87):  # keys given in full or by their seed
    dsa = lambda name, f, k=k: op(f"ML-DSA-{k}.{name}")(lambda *a: (
        f"import {A}Signature::ML_DSA::Instantiations::ML_DSA_{k}\nimport submodule TestAPI as T", f(*a)))
    private = lambda sk: f"(T::KeyGen_internal {octets(sk)}).1" if size(sk) == 256 else octets(sk)
    whole = lambda m: f"(join {octets(m)})" if m[0] == "x" else turned(m)
    dsa("KeyGen_internal", lambda x, pk, sk: f"T::KeyGen_internal {octets(x)} == ({octets(pk)}, {octets(sk)})")
    dsa("KeyGen", lambda x, pk, sk: f"KeyGen (Some {octets(x)}) == Some ({octets(pk)}, {octets(sk)})")
    dsa("publicKey", lambda x, pk: f"(T::KeyGen_internal {octets(x)}).0 == {octets(pk)}")
    dsa("Sign_internal", lambda sk, m, r, s: f"T::Sign_internal {private(sk)} {whole(m)} {octets(r)} == {octets(s)}")
    dsa("Verify_internal", lambda pk, m, s, v: f"T::Verify_internal {octets(pk)} {whole(m)} {octets(s)} == {truth(v)}")
    dsa("Sign", lambda sk, m, c, r, s: f"Sign {private(sk)} {whole(m)} {octets(c)} (Some {'zero' if r == '0' else octets(r)}) == {some(s, octets)}")
    dsa("Verify", lambda pk, m, s, c, v: f"(Verify {octets(pk)} {whole(m)} {octets(s)} {octets(c)} == Some True) == {truth(v)}")

# The parts of ML-DSA, in their plain text (D) and in their faster one (F). Refusals are preconditions, except for hints.
def lattice(name, f, tau=39, lam=128, g1=17, g2=88, k=4, l=4, eta=2, omega=80):
    values = f"τ = {tau};λ = {lam};γ1 = 2 ^^ {g1};γ2 = 8380416 / {g2};k = {k};ell = {l};η = {eta};ω = {omega}".split(";")
    head = "".join(f"import {A}Signature::ML_DSA::{m}Specification as {x} where\n" + "".join(f"  type {v}\n" for v in values)
                   for m, x in (("", "D"), ("Optimized", "F")))
    op(name)(lambda *a: (head, " && ".join(f"({f(*a).replace('%', x + '::')})" for x in "DF")))

def ring(v, kind="Integer"):
    """Polynomials, with four bytes for each coefficient."""
    need(v[0] == "x" and size(v) % 8192 == 0)
    data = bytes.fromhex(v[1:])
    return f"(split`{{each=256}} (map fromInteger {[int.from_bytes(data[i:i + 4], 'little', signed=True) for i in range(0, len(data), 4)]}) : [_][256]{kind})"

field = lambda v: ring(v, "(Z 8380417)")
hints = lambda v: parts(need(v[0] == "b") or v, 256)
filled = lambda v: f"(repeat (repeat (fromInteger ({v}))))"
lattice("modPM", lambda m, n, r: need(int(m) >= 0) or f"%modPlusMinus`{{{n}}} {m} == {r}")
lattice("norm", lambda k, v, r, s: need(k != "0") or f"(%infNormR {ring(v)}, %infNormRq {field(v)}) == ({r}, {s})")
lattice("H", lambda s, n, o: need(n.isdigit()) or (f"%H {octets(s)}" if s[0] == "x" else f"%HBits {turned(s)}") + f" == {octets(o)}")
lattice("G", lambda s, n, o: need(n.isdigit()) or f"%G {octets(s)} == {octets(o)}")
lattice("IntegerToBits", lambda x, n, y: f"%IntegerToBits`{{{n}}} {x} == {word(y)}")
lattice("IntegerToBytes", lambda x, n, y: f"%IntegerToBytes`{{{n}}} {x} == {octets(y)}")
lattice("BitsToInteger", lambda y, x: f"%BitsToInteger {word(y)} == {x}")
lattice("BitsToBytes", lambda y, z: f"%BitsToBytes {word(y)} == {octets(z)}")
lattice("BytesToBits", lambda z, y: f"%BytesToBits {octets(z)} == {word(y)}")
lattice("CoeffFromThreeBytes", lambda b, z: f"%CoeffFromThreeBytes 0x{b[1:3]} 0x{b[3:5]} 0x{b[5:]} == {some(z, '({})'.format)}")
lattice("SimpleBitPack", lambda w, b, v: f"%SimpleBitPack`{{{b}}} ({ring(w)} @ 0) == {octets(v)}")
lattice("BitPack", lambda w, a, b, v: f"%BitPack`{{{a}, {b}}} ({ring(w)} @ 0) == {octets(v)}")
lattice("SimpleBitUnpack", lambda v, b, w: f"[%SimpleBitUnpack`{{{b}}} {octets(v)}] == {ring(w)}")
lattice("BitUnpack", lambda v, a, b, w: f"[%BitUnpack`{{{a}, {b}}} {octets(v)}] == {ring(w)}")
lattice("RejNTTPoly", lambda s, a: f"[%RejNTTPoly {octets(s)}] == {field(a)}")
lattice("Power2Round", lambda r, a, b: f"%Power2Round {filled(r)} == ({filled(a)}, {filled(b)})")
for f in "NTT", "NTTinv":
    lattice(f, lambda w, v, f=f: f"map %{f.replace('i', 'I')} {field(w)} == {field(v)}")
for f in "AddNTT", "MultiplyNTT":
    lattice(f, lambda a, b, c, f=f: f"zipWith %{f} {field(a)} {field(b)} == {field(c)}")
lattice("AddVectorNTT", lambda _, v, w, u: f"%AddVectorNTT {field(v)} {field(w)} == {field(u)}")
lattice("ScalarVectorNTT", lambda _, c, v, w: f"%ScalarVectorNTT ({field(c)} @ 0) {field(v)} == {field(w)}")
lattice("MatrixVectorNTT", lambda k, l, m, v, w: need(k + l == "32") or
        f"%MatrixVectorNTT (split {field(m)}) {field(v)} == {field(w)}", k=3, l=2)
for p, *values in (44,), (65, 49, 192, 19, 32, 6, 5, 4, 55), (87, 60, 256, 19, 32, 8, 7, 2, 75):
    part = lambda name, f: lattice(f"ML-DSA-{p}.{name}", f, *values)
    part("CoeffFromHalfByte", lambda b, z: f"%CoeffFromHalfByte {b} == {some(z, '({})'.format)}")
    part("HintBitPack", lambda h, y: f"%HintBitPack {hints(h)} == {octets(y)}")
    part("HintBitUnpack", lambda y, h: f"%HintBitUnpack {octets(y)} == {some(h, hints)}")
    part("pkEncode", lambda r, t, pk: f"%pkEncode {octets(r)} {ring(t)} == {octets(pk)}")
    part("pkDecode", lambda pk, r, t: f"%pkDecode {octets(pk)} == ({octets(r)}, {ring(t)})")
    part("skEncode", lambda *a: f"%skEncode {' '.join([*map(octets, a[:3]), *map(ring, a[3:6])])} == {octets(a[6])}")
    part("skDecode", lambda *a: f"%skDecode {octets(a[0])} == ({', '.join([*map(octets, a[1:4]), *map(ring, a[4:])])})")
    part("sigEncode", lambda c, z, h, s: f"%sigEncode {octets(c)} {ring(z)} {hints(h)} == {octets(s)}")
    part("sigDecode", lambda s, c, z, h: f"%sigDecode {octets(s)} == ({octets(c)}, {ring(z)}, {some(h, hints)})")
    part("w1Encode", lambda w, v: f"%w1Encode {ring(w)} == {octets(v)}")
    for f in "SampleInBall", "RejBoundedPoly":
        part(f, lambda s, c, f=f: f"[%{f} {octets(s)}] == {ring(c)}")
    part("ExpandA", lambda s, a: f"join (%ExpandA {octets(s)}) == {field(a)}")
    part("ExpandS", lambda s, a, b: f"%ExpandS {octets(s)} == ({ring(a)}, {ring(b)})")
    part("ExpandMask", lambda s, n, y: f"%ExpandMask {octets(s)} {n} == {ring(y)}")
    part("Decompose", lambda r, a, b, c, d: f"(%Decompose {filled(r)}, %HighBits {filled(r)}, %LowBits {filled(r)}) == "
         f"(({filled(a)}, {filled(b)}), {filled(c)}, {filled(d)})")
    part("MakeHint", lambda z, r, h: f"%MakeHint {filled(z)} {filled(r)} @ 0 @ 0 == {truth(h)}")
    part("UseHint", lambda h, r, v: f"%UseHint (repeat (repeat {truth(h)})) {filled(r)} == {filled(v)}")
    part("vec", lambda z, r, h, *o: f"(%Power2Round {field(r)}, %Decompose {field(r)}, %MakeHint {field(z)} {field(r)}, "
         f"%UseHint {hints(h)} {field(r)}) == (({ring(o[0])}, {ring(o[1])}), ({ring(o[2])}, {ring(o[3])}), {hints(o[6])}, {ring(o[7])})")

def translated(name, rest):
    if name == "DRBG-CTR":
        return drbg(rest[:rest.index("=>")], rest[rest.index("=>") + 1:])
    for f in OPS[name]:
        try:
            return f(*(v for v in rest if v != "=>"))
        except (TypeError, KeyError):  # another form of arguments
            pass
    raise KeyError

SLOW = r"ML-KEM|ML-DSA-..\.(KeyGen|publicKey|Sign|Verify)|\w*NTT|WOTS|ltree"
lines = collections.defaultdict(list)
for file in files:
    for i, line in enumerate(open(file), 1):
        name, *rest = line.split() or "#"
        try:
            label = f"{name}-{rest[0]}" if name.startswith("aead-") else name
            lines[label].append((f"{file}:{i}", rest[-1] in ("fail", "0", "b0"), *translated(name, rest)))
        except (KeyError, ValueError, IndexError):
            pass
work = collections.defaultdict(list)
for name, found in lines.items():
    most, batch = int(os.environ.get("MOST", 40)), 8
    if re.match(SLOW, name):  # a signature of ML-DSA takes minutes
        most, batch = -(-most // 8) if ".Sign" not in name else max(most // 40, "44" in name), 1
        found.sort(key=lambda line: (line[1], len(line[3])))
    for j, (at, refusal, head, test) in enumerate(found[::-(-len(found) // most) or 1] if most else []):
        work[name, head, j // batch].append((at, refusal, test))

def run(key):
    with tempfile.TemporaryDirectory() as d:
        head = key[1]
        open(f"{d}/Main.cry", "w").write(f"module Main {head}" if head[0] == "=" else f"module Main where\n{head}\n")
        load = f":m {head[7:]}" if head.count(" ") == 1 else f":l {d}/Main.cry"  # which shows their private names
        open(f"{d}/batch", "w").write(load + "\n" + "".join(f'"line"\n{test}\n' for *_, test in work[key]))
        out = subprocess.run(["cryptol", "-b", f"{d}/batch"], cwd=specs, capture_output=True, text=True).stdout
    first, *answers = out.split("[0x6c, 0x69, 0x6e, 0x65]\n")
    return [first[first.index("rror"):] if "rror" in first else a for a in answers] + ["no answer"] * (len(work[key]) - len(answers))

work = dict(sorted(work.items(), key=lambda w: ".Sign" not in w[0][0]))
count, wrong = collections.Counter(), collections.defaultdict(list)
with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
    for key, answers in zip(work, pool.map(run, work)):
        for (at, refusal, _), a in zip(work[key], answers):
            typed = any(e in a for e in ("Unsolvable constraint", "Unsolved constraint", "Type mismatch"))
            verdict = "same" if a.split()[-1:] == ["True"] or refusal and "Backtrace" in a else "outside" if typed else "differ"
            count[key[0], verdict] += 1
            wrong[key[0]] += [f"{at}: {' '.join(a.split())[:200]}"] * (verdict == "differ")
for name in sorted({name for name, _ in count}):
    print(name, *(count[name, v] for v in ("same", "outside", "differ")), *("\n  " + w for w in wrong[name][:3]))
total = lambda v: sum(n for (_, w), n in count.items() if w == v)
print(total("same"), "the same,", total("outside"), "outside their types,", total("differ"), "differ")
sys.exit(total("differ") > 0)
