#!/usr/bin/env python3
"""key-formats-second.py TEXTS WYCHEPROOF ACVP OUT: writes the fixed vectors for the second texts of X.690 and of
RFCs 5480, 8410, 9881, 9909 and 9935, from the examples, tables and modules of the texts and from published sets."""
import base64, hashlib, itertools, json, re, sys
texts, wycheproof, acvp, out = sys.argv[1:]
x = lambda s: "x" + s.hex()
h = bytes.fromhex
digest = lambda s: x(hashlib.shake_256(s).digest(32))
text = lambda name: open(f"{texts}/{name}.txt").read()
groups = lambda name: json.load(open(f"{wycheproof}/{name}_test.json"))["testGroups"]

def write(doc, name, lines):
    open(f"{out}/{doc}Second/{name}.vec", "w").write("".join(l + "\n" for l in lines))

def pems(name):
    """The textual encodings in a text, in order."""
    found = re.findall(r"-----BEGIN [A-Z ]+-----(.*?)-----END", text(name), re.S)
    return [base64.b64decode(re.sub(r"\s", "", b)) for b in found]

def tlv(tag, *parts):
    c = b"".join(parts)
    n = len(c).to_bytes((len(c).bit_length() + 7) // 8 or 1)
    return bytes([tag]) + (n if len(c) < 128 else bytes([128 + len(n)]) + n) + c

def inside(s):
    """The complete encodings inside a constructed encoding or an octet string."""
    def head(s):
        return (2, s[1]) if s[1] < 128 else (2 + s[1] - 128, int.from_bytes(s[2:2 + s[1] - 128]))
    start, n = head(s)
    s, parts = s[start:start + n], []
    while s:
        start, n = head(s)
        parts.append(s[:start + n]); s = s[start + n:]
    return parts

def body(s):
    return s[2 if s[1] < 128 else 2 + s[1] - 128:]

def both(op, args, enc, shown=None):
    return [f"{op} {args} => {x(enc)}", f"{op}? {x(enc)} => {shown or args}"]

def identifiers(name):
    """The object identifiers that a text assigns, also in comments."""
    known = {}
    for n, arcs in re.findall(r"([\w-]+)\s+OBJECT IDENTIFIER\s+::=\s+\{(.*?)\}", text(name), re.S):
        value = []
        for a in re.findall(r"[\w-]+\(\d+\)|[\w-]+", arcs.replace("--", " ")):
            value += known[a] if a in known else [int(re.search(r"(\d+)\)?$", a)[1])]
        assert known.setdefault(n, value) == value, n
    return known

def oid(v):
    def sub(n):
        return bytes([n & 127]) if n < 128 else bytes(b | 128 for b in sub(n >> 7)) + bytes([n & 127])
    return tlv(6, *map(sub, [40 * v[0] + v[1], *v[2:]]))

arcs = lambda v: " ".join(map(str, v))
BITS = "digitalSignature nonRepudiation keyEncipherment dataEncipherment keyAgreement keyCertSign cRLSign encipherOnly decipherOnly".split()
def usages(rule):
    return "b" + "".join("01"[bool(rule({b for i, b in enumerate(BITS) if u >> i & 1}))] for u in range(512))
S = lambda names: set(names.split())
one_way = lambda u: not S("encipherOnly decipherOnly") <= u
general = lambda ca, u: u and (ca or "keyCertSign" not in u)

# X.690
jones = "x4a6f6e6573"
L = ["length 38 => x26", "length 201 => x81c9", "length 127 => x7f", "length 128 => x8180", "length 256 => x820100",
     f"length {256**126 - 1} => xfe" + "ff" * 126, f"length {256**126} => fail", "rules => 2 1 1 2 1 2 1",
     "identifier 0 30 0 => x1e", "identifier 1 31 1 => x7f1f", "identifier 2 127 0 => x9f7f", "identifier 3 128 1 => xff8100",
     *both("boolean", "1", h("0101ff")), *both("boolean", "0", h("010100")), "null => x0500", "null? x0500 =>",
     *both("bits", "b" + bin(0x10a3b5f291cd)[3:], h("0307040a3b5f291cd0")), *both("bits", "b", h("030100")),
     *both("smith", "x536d697468 1", h("300a1605536d6974680101ff")), *both("oid", "2 999 3", h("0603883703")),
     *both("type1", jones, h("1a054a6f6e6573")), *both("type2", jones, h("43054a6f6e6573")),
     *both("type3", jones, h("a20743054a6f6e6573")), *both("type4", jones, h("670743054a6f6e6573")),
     *both("type5", jones, h("82054a6f6e6573")), *both("named", "0", h("030100")), *both("named", "16", h("03020308")),
     *both("named", "256", h("0303070080")), *both("enumerated", "-1", h("0a01ff")), *both("four", "x01020304", h("040401020304")),
     *both("bag", "x x00 x00 x01 x0000", h("310f040004010004010004010104020000"), "x x00 x00 x0000 x01"), "bag x01 x => x31050400040101",
     *both("set", "1 0 2 0", h("3106810102830101")), *both("set", "1 1 2 1", h("31090101ff830101850102")),
     *both("default", "20 0 5", h("30050403020105")), *both("default", "1 1 5", h("300c020101a00205000403020105")),
     *both("any", "0 16 1 x0500", h("30020500")), *both("any", "3 31 0 x", h("df1f00")), "any 0 0 0 x => fail",
     "any 0 16 1 x05 => fail", "next x05000500 => 0 5 0 x x0500", "split x05000101ff => 0 5 0 x 0 1 0 xff", "split x =>"]
for z, e in [(0, "00"), (127, "7f"), (128, "0080"), (255, "00ff"), (256, "0100"), (-128, "80"), (-129, "ff7f"), (-32768, "8000")]:
    L += both("integer", str(z), tlv(2, h(e)))
for X, Y in (0, 0), (0, 39), (1, 0), (1, 39), (2, 0), (2, 47), (2, 48):
    L += both("oid", f"{X} {Y}", oid([X, Y]))
refused = {"boolean": "010101 0100 01020000 2101ff 0201ff 018101ff 0101ff00", "integer": "0200 02020001 0202ff80 020100ff 2203020100",
    "null": "050100 058100 2500 05", "bits": "0300 030101 030208ff 030204f1 23800303000a3b0305045f291cd00000 2303030100",
    "named": "03020000 03020200 03020304f0 0303000100", "octets": "2400 24030401aa 04810100 0482000100 048000 04ff 0402aa 1f0400",
    "oid": "0600 060180 06028001 06022a80 06032a8001 2600", "type1": "3a0904034a6f6e04026573 3a8004034a6f6e040265730000",
    "type3": "820743054a6f6e6573 a20943054a6f6e65730500 a2054a6f6e6573", "integers": "1000 3080 30800000 30030101ff 3003020100ff",
    "bag": "3106040101040100 31070402000004010a 3000", "four": "0403010203 04050102030405",
    "set": "3106830101810102 31098101028301010101ff 3109010100810102830101 3103830101 3109810102830101850102",
    "default": "30080201140403020105 300704050201050500 30060404020200050 3009a00205000201010403020105".replace("050 ", "05 "),
    "any": "0000 30020000 300105 1f1e00 1f801f00 1f 3004308100"}
L += [f"{op}? x{e} => fail" for op, es in refused.items() for e in es.split()]
vis = lambda s: tlv(0x1a, s.encode())
name = lambda *n: tlv(0x61, *map(vis, n))
date = lambda t, s: tlv(t, tlv(0x43, s.encode()))
kids = tlv(0xa3, tlv(0x31, name("Ralph", "T", "Smith"), date(0xa0, "19571111")), tlv(0x31, name("Susan", "B", "Jones"), date(0xa0, "19590717")))
parts = [name("John", "P", "Smith"), tlv(0xa0, vis("Director")), h("420133"), date(0xa1, "19710917"), tlv(0xa2, name("Mary", "T", "Smith")), kids]
assert tlv(0x60, *parts)[:3] == h("608185")
ordered = [parts[i] for i in (0, 2, 1, 3, 4, 5)]
L += [f"record {x(tlv(0x60, *parts))} => fail", f"record {x(tlv(0x60, *ordered))} => 51 2", f"record {x(tlv(0x60, *ordered[:5]))} => 51 0"]
write("X690", "text", L)
L = []
for g in groups("ecdsa_secp256r1_sha256"):
    for t in g["tests"]:
        if t["result"] == "valid":
            L += [f"integers? x{t['sig']} => " + arcs(int.from_bytes(body(p)) for p in inside(h(t["sig"])))][:t["tcId"] % 4 == 0]
        elif "BerEncodedSignature" in t["flags"]:
            L.append(f"integers? x{t['sig']} => fail")
write("X690", "wycheproof", L)

# RFC 5480
ids = identifiers("rfc5480-layout")
curves = re.findall(r"(sec[pt]\w+) OBJECT", text("rfc5480-layout"))[:15]
key = lambda use, curve, point: tlv(0x30, tlv(0x30, oid(ids[use]), curve), tlv(3, b"\0", point))
L = [f"use {i} => {arcs(ids[n])}" for i, n in enumerate(["id-ecPublicKey", "id-ecDH", "id-ecMQV"])]
L += ["arc 0 => 1 3 6 1 5 5 7 0 45"]
L += [f"arc {i + 1} => {arcs(ids[n])}" for i, n in enumerate(["rsaEncryption", "id-dsa", "dhpublicnumber", "id-keyExchangeAlgorithm"])]
names = ("id-md2 id-md5 md2WithRSAEncryption md5WithRSAEncryption sha1WithRSAEncryption id-dsa-with-sha1 id-dsa-with-sha224 "
         "id-dsa-with-sha256 id-sha1 id-sha224 id-sha256 id-sha384 id-sha512 ecdsa-with-SHA1 ecdsa-with-SHA224 ecdsa-with-SHA256 "
         "ecdsa-with-SHA384 ecdsa-with-SHA512").split()
for i, n in enumerate(names):
    rule = re.search(rf"Parameters are (\w+)[ \w]*\s+(?:Turner.*\s+.*\s+)?(?:-- )?{n}\s", text("rfc5480-layout"))[1]
    L += [f"algorithm? {x(tlv(0x30, oid(ids[n])))} => {'fail' if rule == 'NULL' else i}",
          f"algorithm? {x(tlv(0x30, oid(ids[n]), h('0500')))} => {'fail' if rule == 'ABSENT' else i}",
          f"algorithm? {x(tlv(0x30, oid(ids[n]), h('020100')))} => fail"]
for i, use in enumerate(["id-ecPublicKey", "id-ecDH", "id-ecMQV"]):
    for first in range(9):
        k = key(use, oid([1, 2, 3]), bytes([first, 9]))
        L += both("key", f"{i} x0{first}09 1 2 3", k) if first in (2, 3, 4) else [f"key? {x(k)} => fail"]
    L += [f"key? {x(key(use, p, h('0409')))} => fail" for p in (b"", h("0500"), h("3003020101"))]
    L += [f"anyKey? {x(key(use, b'', h('80')))} => b10000000 {arcs(ids[use])} fail",
          f"anyKey? {x(key(use, h('0500'), b''))} => b {arcs(ids[use])} 0 5 0 x",
          f"accept 0 {x(key(use, oid([1, 2, 3]), h('0409')))} => fail 1", f"accept 0 {x(key(use, oid(ids['secp256r1']), h('0409')))} => fail 2",
          f"accept 1 {x(key(use, oid(ids['secp256r1']), h('00')))} => fail 0"]
    for ca in 0, 1:
        rule = (lambda u: u <= S("digitalSignature nonRepudiation keyAgreement" + " keyCertSign cRLSign" * ca) |
                (S("encipherOnly decipherOnly") if "keyAgreement" in u else set()) and one_way(u)) if i == 0 else (
                lambda u: u in (S("keyAgreement"), S("keyAgreement encipherOnly"), S("keyAgreement decipherOnly")))
        L.append(f"permitted {i} {ca} => {usages(rule)}")
# (0, 1) has order 2 on sect163k1.
low = key("id-ecPublicKey", oid(ids["sect163k1"]), b"\4" + bytes(41) + b"\1")
L += [f"accept 0 {x(low)} => fail 3", f"accept 1 {x(low)} => 0 1 0 1", f"key? {x(tlv(0x30, inside(low)[0], h('03020104')))} => fail"]
L += [f"general {ca} => {usages(lambda u: general(ca, u))}" for ca in (0, 1)]
L += ["recommendedUsage => " + usages(lambda u: not (u & S("keyCertSign cRLSign") and u & S("keyAgreement encipherOnly decipherOnly")))]
L += both("keyUsage", "97", h("03020186")) + both("keyUsage", "272", h("0303070880"))
first, second = text("rfc5480-layout").replace("secp163r2", "sect163r2").split("Minimum")[1:3]
for row, best in zip(first.split("---------+----------+------------+-----------")[1:6], re.findall(r"(\d+) +\| \d+ +\| SHA-(\d+) +\| (\w+)", second)):
    s, low, high = re.search(r"(\d+) +\| (\d+)[-+](\d*)", row).groups()
    sizes = [n if n != "1" else "160" for n in re.findall(r"SHA-(\d+)", row)]
    named = sorted(curves.index(c) for c in re.findall(r"sec\w+", row))
    L += [f"row {s} => {arcs(sizes + named)} {best[1]} {curves.index(best[2])}", f"strength {low} => {s}", f"strength {high or 9999} => {s}"]
L += ["strength 159 => fail"]
I = lambda n: tlv(2, bytes([n]))
v = tlv(0x30, h("030204a0"), I(9))
L += both("dh", "23 5 11 fail", tlv(0x30, I(23), I(5), I(11))) + both("dh", "23 5 11 2", tlv(0x30, I(23), I(5), I(11), I(2)))
L += both("dh", "23 5 11 fail b1010 9", tlv(0x30, I(23), I(5), I(11), v)) + both("dh", "23 5 11 2 b1010 9", tlv(0x30, I(23), I(5), I(11), I(2), v))
L += [f"dh? {x(tlv(0x30, I(23), I(5), I(11), v, I(2)))} => fail", f"dh? {x(tlv(0x30, I(23), I(5)))} => fail"]
L += both("kea", "x0102", h("04020102")) + both("dhKey", "5", I(5)) + both("dsaKey", "6", I(6)) + both("dss", "1 2 3", tlv(0x30, I(1), I(2), I(3)))
write("Rfc5480", "text", L)
nist = {"p": "P-", "k": "K-", "r": "B-"}
L, seen = [], set()
for g in json.load(open(f"{acvp}/ECDSA-KeyVer-1.0/internalProjection.json"))["testGroups"]:
    i = [nist["p" if c[3] == "p" else c[7]] + c[4:7] for c in curves].index(g["curve"])
    n = (int(curves[i][4:7]) + 7) // 8
    for t in g["tests"][:3]:
        qx, qy = int(t["qx"], 16), int(t["qy"], 16)
        if max(qx, qy) < 256**n:
            k = key("id-ecPublicKey", oid(ids[curves[i]]), b"\4" + qx.to_bytes(n) + qy.to_bytes(n))
            L += [f"on {i} {x(k)} => {int(t['testPassed'])}"] + [f"ofPoint 0 {i} 0 {qx} {qy} => {x(k)}"] * t["testPassed"]
for c, step in ("secp256r1", 3), ("secp521r1", 12), ("sect283k1", 12):
    for g in groups(f"ecdh_{c}"):
        for t in g["tests"]:
            good = t["result"] == "valid" or t["flags"] == ["CompressedPublic", "CompressedPoint"] and t["result"] != "invalid"
            if t["tcId"] % (step * (4 if good else 1)) == 0 or "CompressedPublic" in t["flags"]:
                L.append(f"on {curves.index(c)} x{t['public']} => {int(good)}")
write("Rfc5480", "published", L)
L = []
for g in groups("ecdsa_secp384r1_sha384"):
    for t in g["tests"]:
        if t["result"] == "valid":
            L += [f"signature? x{t['sig']} => " + arcs(int.from_bytes(body(p)) for p in inside(h(t["sig"])))][:t["tcId"] % 8 == 0]
        elif {"BerEncodedSignature", "InvalidTypesInSignature"} & set(t["flags"]):
            L.append(f"signature? x{t['sig']} => fail")
write("Rfc5480", "signatures", L)

# RFC 8410
ids = identifiers("rfc8410-layout")
pub, priv, full, _, cert, _, _, ber, unmasked, short1, short2 = pems("rfc8410-layout")
k, A, attrs = priv[-32:], pub[-32:], b"\x31" + inside(full)[3][1:]
algs = ["X25519", "X448", "Ed25519", "Ed448"]
L = [f"names {i} => {x(n.encode())} {x(b'ECDH' if i < 2 else b'EdDSA')} {16 if i < 2 else 99} {arcs(ids['id-' + n])}" for i, n in enumerate(algs)]
L += ["module => 1 3 6 1 5 5 7 0 93", *both("public", f"2 {x(A)}", pub), *both("private", f"2 {x(k)} fail fail", priv),
      *both("private", f"2 {x(k)} {x(attrs)} {x(A)}", full), f"acceptPrivate 1 {x(full)} => 2 {x(k)} {x(attrs)} {x(A)}",
      f"issuedBy {x(pub)} {x(cert)} => 1 1", f"issue 2 {x(k)} {x(inside(cert)[0])} => {x(cert)}",
      f"acceptPublic {x(inside(inside(cert)[0])[6])} => 0 {x(inside(inside(cert)[0])[6][-32:])}",
      f"anyPackage? {x(full)} => {x(tlv(4, k))} {x(attrs)} b{bin(int.from_bytes(b'1' + A))[-256:]} 1 3 101 112"]
L += [f"acceptPrivate 0 {x(bad)} => fail 0" for bad in (ber, unmasked, short1, short2)]
package = lambda version, a, k, *more: tlv(0x30, I(version), tlv(0x30, oid(ids["id-" + a])), tlv(4, tlv(4, k)), *more)
# The incorrect keys again, with the implicit tag that RFC 5958 gives to the public key.
u, uA = inside(unmasked)[2][-32:], unmasked[-32:]
again = package(1, "X25519", u, tlv(0x81, b"\0", uA))
L += [f"acceptPrivate 1 {x(again)} => fail 1", f"acceptPrivate 0 {x(again)} => 0 {x(u)} fail {x(uA)}"]
L += [f"acceptPrivate 0 {x(package(1, 'Ed25519', inside(s)[2][-32:], tlv(0x81, b'', s[-32:])))} => fail 0" for s in (short1, short2)]
L += [f"acceptPrivate 0 {x(bad)} => fail {e}" for e, bad in [(0, package(1, "Ed25519", k)), (0, package(0, "Ed25519", k, tlv(0x81, b"\0", A))),
      (0, package(2, "Ed25519", k, tlv(0x81, b"\0", A))), (0, package(1, "Ed25519", k, tlv(0x81, b"\0", A), h("820100"))),
      (0, package(1, "Ed25519", k, tlv(0x81, b"\0", A), h("a000"))), (0, package(1, "Ed25519", k, tlv(0x81, A))),
      (2, package(1, "X25519", k, tlv(0x81, b"\0", A))), (2, package(1, "Ed25519", A, tlv(0x81, b"\0", A))), (0, package(0, "Ed448", k)),
      (0, tlv(0x30, I(0), tlv(0x30, oid(ids["id-Ed25519"]), h("0500")), tlv(4, tlv(4, k)))),
      (0, tlv(0x30, I(0), tlv(0x30, oid(ids["id-Ed25519"])), tlv(4, k)))]]
L += [f"acceptPrivate 0 {x(package(0, 'Ed25519', k, h('a000')))} => 2 {x(k)} x3100 fail"]
for a, n, low, top in ("X25519", 32, 8, 0x40), ("X448", 56, 4, 0x80):
    for first, last, ok in (low, top, 1), (low // 2, top, 0), (1, top, 0), (0, top - 1, 0), (0, 2 * top - 1, 1), (0, 0xc0, a == "X448"):
        s = bytes([first]) + bytes(n - 2) + bytes([last])
        L.append(f"acceptPrivate 1 {x(package(0, a, s))} => " + (f"{algs.index(a)} {x(s)} fail fail" if ok else "fail 1"))
spki = lambda a, A: tlv(0x30, tlv(0x30, oid(ids["id-" + a])), tlv(3, b"\0", A))
L += [f"acceptPublic {x(spki('Ed25519', bytes([2]) + bytes(31)))} => fail 1", f"acceptPublic {x(spki('Ed448', bytes([2]) + bytes(56)))} => fail 1",
      f"acceptPublic {x(spki('X25519', bytes([255] * 32)))} => 0 x{'ff' * 32}", f"issuedBy {x(spki('X25519', A))} {x(cert)} => 0 0",
      f"issuedBy {x(pub)} {x(cert[:-1] + b'1')} => 0 0"]
never = S("keyEncipherment dataEncipherment keyAgreement encipherOnly decipherOnly")
for i, ca in itertools.product(range(4), (0, 1)):
    old = (lambda u: "keyAgreement" in u and one_way(u)) if i < 2 else lambda u: u & S("nonRepudiation digitalSignature" + " keyCertSign cRLSign" * ca)
    L.append(f"published {i} {ca} => {usages(old)}")
    for crl in 0, 1:
        def new(u):
            if i < 2:
                return u in (S("keyAgreement"), S("keyAgreement encipherOnly"), S("keyAgreement decipherOnly"))
            end = ca or u & S("nonRepudiation digitalSignature cRLSign") and not u & never and "keyCertSign" not in u
            issuer = not crl or "cRLSign" in u and not u & never and (not ca or "keyCertSign" in u)
            return end and issuer and (not ca or "keyCertSign" in u and not u & never)
        L.append(f"permitted {i} {ca} {crl} => {usages(new)}")
write("Rfc8410", "text", L)
L = [f"agree x{t['private']} x{t['public']} => {'fail' if t['result'] == 'invalid' else 'x' + t['shared']}"
     for c in ("x25519", "x448") for g in groups(c + "_asn") for t in g["tests"] if t["result"] == "invalid" or t["tcId"] % 16 == 0]
L += [f"acceptPublic x{g['publicKeyDer']} => {i} x{g['publicKey']['pk']}" for i, c in ((2, "ed25519"), (3, "ed448")) for g in groups(c)[:12]]
write("Rfc8410", "wycheproof", L)

signing = lambda ca: usages(lambda u: u & S("digitalSignature nonRepudiation keyCertSign cRLSign") and not u & never and general(ca, u))

def lattice(doc, name, ids, seed, extra):
    """The examples that RFC 9881 and RFC 9935 share: three forms of three private keys, and three public keys."""
    p = pems(name)
    L, expanded = [], [body(inside(inside(p[3 * i + 1])[2])[0]) for i in range(3)]
    for i in range(3):
        pk, sk = body(inside(p[9 + i])[1])[1:], expanded[i]
        L += [f"public? {x(p[9 + i])} => {i} {digest(pk)}", f"private {i} {x(seed)} fail fail => {x(p[3 * i])}",
              f"private? {x(p[3 * i])} => {i} {x(seed)} fail fail", f"accept 1 {x(p[3 * i])}{extra} => {i} {digest(pk)}",
              f"accept 1 {x(p[3 * i + 1])}{extra} => {i} {digest(pk)}", f"accept 1 {x(p[3 * i + 2])}{extra} => {i} {digest(pk)}"]
        head = inside(p[3 * i])[1]
        wrap = lambda v, inner, *more: tlv(0x30, I(v), head, tlv(4, inner), *more)
        L += [f"private? {x(wrap(0, bad))} => fail" for bad in (seed, tlv(4, seed), tlv(0x80, seed[1:]), tlv(0xa0, tlv(4, seed)),
              tlv(0x80, seed) + h("0500"), b"\x80\x81" + tlv(0x80, seed)[1:], tlv(0x30, tlv(0x80, seed)), tlv(0x30, tlv(4, seed)))]
        L += [f"private? {x(tlv(0x30, I(0), tlv(0x30, body(head), h('0500')), tlv(4, tlv(0x80, seed))))} => fail"]
        if i == 0:
            good, bad = (wrap(1, tlv(0x80, seed), tlv(0x81, b"\0", k)) for k in (pk, pk[::-1]))
            L += [f"public 0 {x(pk)} => {x(p[9])}", f"private 0 {x(seed)} {x(sk)} fail => {x(p[2])}", f"private? {x(p[1])} => 0 fail {digest(sk)} fail",
                  f"private? {x(p[2])} => 0 {x(seed)} {digest(sk)} fail", f"private? {x(good)} => 0 {x(seed)} fail {digest(pk)}",
                  f"accept 1 {x(good)}{extra} => 0 {digest(pk)}", f"accept 1 {x(bad)}{extra} => fail {4 - bool(extra)}",
                  f"raw 0 {x(tlv(4, pk))} => {digest(pk)}", f"raw 1 {x(tlv(4, pk))} => fail", f"raw 0 {x(tlv(4, pk[1:]))} => fail",
                  f"public? {x(tlv(0x30, inside(p[10])[0], inside(p[9])[1]))} => fail"]
    return p, L, expanded

# RFC 9881
ids = identifiers("rfc9881-layout")
seed = bytes(range(32))
p, L, expanded = lattice("Rfc9881", "rfc9881-layout", ids, seed, "")
table = re.findall(r"\| (\d) +\| \((\d),(\d)\) \| (\d) +\| (\d+) +\| (\d+) +\| 32 +\| (\d+)", text("rfc9881-layout"))
L += [f"level {i} => {arcs(row)} {arcs(ids[f'id-ml-dsa-{n}'])}" for i, (row, n) in enumerate(zip(table, (44, 65, 87)))]
L += ["module => 1 3 6 1 5 5 7 0 119", f"permitted 0 => {signing(0)}", f"permitted 1 => {signing(1)}", "generate 0 fail => fail",
      f"generate 0 {x(seed)} => {x(seed)} {digest(body(inside(p[9])[1])[1:])} {digest(expanded[0])}"]
L += [f"accept 1 {x(p[15 + i])} => fail {i + 1}" for i in range(3)]
L += [f"issue 0 {x(seed)} x0500 fail => fail 1", f"signMu 0 {x(seed)} x{'00' * 63} x{'00' * 32} => fail 0", f"signMu 0 {x(seed)} x{'00' * 64} fail => fail 1"]
write("Rfc9881", "text", L)
L = [f"issuedBy {x(p[9 + i])} {x(p[12 + i])} => 1" for i in range(3)] + [f"issuedBy {x(p[9])} {x(p[13])} => 0"]
L += [f"issue {i} {x(seed)} {x(inside(p[12 + i])[0])} x{'00' * 32} => {digest(p[12 + i])}" for i in range(1)]
for i, n in enumerate((44, 65, 87)):
    g = groups(f"mldsa_{n}_sign_seed")[0]
    L.append(f"accept 1 x{g['privateKeyPkcs8']} => {i} {digest(h(g['publicKey']))}")
    for t in [t for t in g["tests"] if "mu" in t][:4]:
        rnd, ctx = t.get("rnd", "00" * 32), t.get("ctx", "")
        L += [f"signMu {i} x{g['privateSeed']} x{t['mu']} x{rnd} => {digest(h(t['sig']))}",
              f"signInternal {i} x{g['privateSeed']} x00{len(ctx) // 2:02x}{ctx}{t['msg']} x{rnd} => {digest(h(t['sig']))}"]
        L += [f"computeMu {i} x{g['publicKey']} x{t['msg']} x{ctx} => x{t['mu']}"] * (i == 0)
L += [f"public? x{g['publicKeyDer']} => fail" for g in groups("mldsa_44_verify") if len(g["publicKey"]) != 2624]
write("Rfc9881", "long", L)

# RFC 9909
ids = identifiers("rfc9909-layout")
pub, priv, cert = pems("rfc9909-layout")
sizes = {n: r for n, *r in re.findall(r"id-\(hash-\)slh-dsa-(\S+) (\d) (\d+) (\d+) (\d+)", text("rfc9909-layout"))}
hashes = dict(re.findall(r"id-hash-slh-dsa-(\w+-\w+)-with-(\w+) OBJECT", text("rfc9909-layout")))
L, number = ["module => 1 3 6 1 5 5 7 0 120", f"permitted 0 => {signing(0)}", f"permitted 1 => {signing(1)}"], {}
L += [f"algorithm {n} => fail" for n in (19, 32, 33, 34, 47)]
for name, v in ids.items():
    if m := re.fullmatch(r"id-(hash-)?slh-dsa-((\w+)-(\d+)(\w))(-with-\w+)?", name):
        number[bool(m[1]), m[2]] = v[-1]
        choices = [int(bool(m[1])), int(m[3] == "shake"), ["128", "192", "256"].index(m[4]), int(m[5] == "f")]
        L.append(f"algorithm {v[-1]} => {arcs(choices + sizes[m[2]])} {['sha256', 'sha512', 'shake128', 'shake256'].index(hashes[m[2]])} {arcs(v)}")
        n = int(m[4]) // 8
        a, b, c, d = (bytes([i] * n) for i in range(4))
        head = tlv(0x30, oid(v))
        L += both("public", f"{v[-1]} {x(c + d)}", tlv(0x30, head, tlv(3, b"\0", c, d)), f"{v[-1]} {x(c)} {x(d)}")
        L += both("private", f"{v[-1]} {x(a + b + c + d)} {x(d + c)}", tlv(0x30, I(1), head, tlv(4, a, b, c, d), tlv(0x81, b"\0", d, c)),
                  f"{v[-1]} {x(a)} {x(b)} {x(c)} {x(d)} {x(d)} {x(c)}")
        L += [f"public? {x(tlv(0x30, head, tlv(3, bytes(2 * n))))} => fail", f"private? {x(tlv(0x30, I(0), head, tlv(4, tlv(4, bytes(4 * n)))))} => fail",
              f"public? {x(tlv(0x30, tlv(0x30, oid(v), h('0500')), tlv(3, bytes(2 * n + 1))))} => fail"]
sk = priv[-64:]
L += both("public", f"20 {x(pub[-32:])}", pub, f"20 {x(pub[-32:-16])} {x(pub[-16:])}")
L += both("private", f"20 {x(sk)} fail", priv, f"20 {' '.join(x(sk[i:i + 16]) for i in range(0, 64, 16))} fail")
write("Rfc9909", "text", L)
hashed = tlv(0x30, tlv(0x30, oid(ids["id-hash-slh-dsa-sha2-128s-with-sha256"])), inside(pub)[1])
L = [f"issuedBy {x(pub)} {x(cert)} => 1", f"issuedBy {x(hashed)} {x(cert)} => 0"]
for g in json.load(open(f"{acvp}/SLH-DSA-sigGen-FIPS205/internalProjection.json"))["testGroups"]:
    name = g["parameterSet"][8:].lower()
    for t in g["tests"]:
        pre = g.get("preHash") == "preHash"
        if t.get("context") == "" and (not pre or t["hashAlg"].lower().replace("-", "").replace("sha2", "sha") == hashes[name]):
            if name[-1] == "f" and (pre or g["deterministic"] == (name[:4] == "sha2")):
                rnd = "0" if g["deterministic"] else "x" + t["additionalRandomness"]
                L.append(f"sign {number[pre, name]} x{t['sk']} x{t['message']} {rnd} => {digest(h(t['signature']))}".lower())
            elif name[-1] == "s" and len(t["message"]) < 1400:
                L.append(f"verify {number[pre, name]} x{t['pk']} x{t['message']} x{t['signature']} => 1".lower())
L += [f"issue 21 x{'00' * 64} x0500 fail => fail"]
write("Rfc9909", "long", L)

# RFC 9935
ids = identifiers("rfc9935")
seed = bytes(range(64))
p, L, expanded = lattice("Rfc9935", "rfc9935", ids, seed, " fail")
table = re.findall(r"\| (\d) +\| ML-KEM-(\d+) +\| (\d+) +\| (\d+)", text("rfc9935"))
L += [f"level {i} => {s} {ek} {dk} {arcs(ids['id-alg-ml-kem-' + n])}" for i, (s, n, ek, dk) in enumerate(table)]
d, z, m = x(seed[:32]), x(seed[32:]), x(bytes(32))
L += [f"permitted => {usages(lambda u: u == S('keyEncipherment'))}", f"generate 0 fail {z} => fail", f"generate 0 {d} fail => fail",
      f"generate 0 {d} {z} => {digest(body(inside(p[9])[1])[1:])} {digest(expanded[0])} {d} {z}"]
L += [f"accept 1 {x(p[15 + i])} {m} => fail {e}" for i, e in enumerate((1, 4, 2, 1))]
ek = lambda s: digest(s[-864:-64])
L += [f"accept 1 {x(p[16])} fail => 0 {ek(p[16])}", f"accept 0 {x(p[18])} {m} => 0 {ek(p[18])}"]
L += [f"public? {x(inside(inside(p[12 + i])[0])[6])} => {i} {digest(body(inside(p[9 + i])[1])[1:])}" for i in range(1)]
write("Rfc9935", "text", L)
