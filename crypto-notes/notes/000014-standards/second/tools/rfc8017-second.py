#!/usr/bin/env python3
"""rfc8017-second.py NAME > ../vectors/Rfc8017Second/NAME.vec, where NAME is text, openssl or edges."""
import hashlib, itertools, math, os, subprocess, sys
here = os.path.dirname(os.path.realpath(__file__))
sys.path += [f"{here}/convert", f"{here}/../../tools/convert"]
from Rfc8017Second import *
h = bytes.fromhex
line = lambda op, args, result: print(f"second.{op} {join(args)} => {join(result)}".replace("  ", " "))
MD2, MD5 = h("06082a864886f70d0202"), h("06082a864886f70d0205")

def text():
    line("pkcs-1", [], ["x06082a864886f70d0101"])
    line("rSAES-OAEP-Default-Identifier", [], ["x300d06092a864886f70d0101073000"])
    line("rSASSA-PSS-Default-Identifier", [], ["x300d06092a864886f70d01010a3000"])
    for prefix in """3020300c06082a864886f70d020205000410 3020300c06082a864886f70d020505000410
            3021300906052b0e03021a05000414 302d300d06096086480165030402040500041c
            3031300d060960864801650304020105000420 3041300d060960864801650304020205000430
            3051300d060960864801650304020305000440 302d300d06096086480165030402050500041c
            3031300d060960864801650304020605000420""".split():
        T = h(prefix) + (H := bytes(range(1, h(prefix)[-1] + 1)))
        oid = T[4:6 + T[5]]
        line("DigestInfo", [x(T)], [x(oid), 1, x(H)])
        for extra in -1, 0, 1:
            EM = b"\0\1" + b"\xff" * (8 + extra) + b"\0" + T
            line("EMSA-PKCS1-ENCODE-table", [128, len(H), 999, 3, x(oid), "x61", len(EM), "x61", x(H)],
                 [x(EM) if extra >= 0 else "fail"])

def openssl():
    oid = lambda s: subprocess.check_output(["openssl", "asn1parse", "-genstr", "OID:" + s, "-noout", "-out", "-"])
    for ours, theirs in {"pkcs-1": "pkcs1", "rsaEncryption": "rsaEncryption", "id-RSAES-OAEP": "RSAES-OAEP",
            "id-pSpecified": "PSPECIFIED", "id-RSASSA-PSS": "RSASSA-PSS", "id-mgf1": "MGF1"}.items():
        line(ours, [], [x(oid(theirs))])
    for s in "md2 md5 sha1 sha224 sha256 sha384 sha512 sha512-224 sha512-256".split():
        d, a = oid(s), oid(s + "WithRSAEncryption")
        line("id-" + s, [], [x(d)])
        line(s + "WithRSAEncryption", [], [x(a)])
        line("signatureAlgorithm", [x(d)], [x(a)])
        line("hashFunction", [x(d)], ["fail" if "md" in s else x(hashlib.new(s.replace("-", "_"), b"a").digest())])

def numbers():
    for r in [], [3], [3, 5], [7, 13], [5, 7, 13], [11, 31, 61, 71]:
        line("lambda", r, [math.lcm(*(p - 1 for p in r))])
    for n in 0, 1, 2, 127, 128, 255, 256, 65535, 65536, 2**64:
        line("lengths", [n], [n.bit_length(), (n.bit_length() + 7) // 8])
        line("OS2IP", [x(n.to_bytes(9, "big"))], [n])
        for k in 0, 1, 2, 3:
            line("I2OSP", [n, k], [x(n.to_bytes(k, "big")) if n < 256**k else "fail"])
    for n in 0, 127, 128, 255, 256, 65535, 65536, 256**126 - 1, 256**126:
        k = (n.bit_length() + 7) // 8
        line("lengthOctets", [n], [x(bytes([n])) if n < 128 else x(bytes([128 + k]) + n.to_bytes(k, "big")) if k < 127 else "fail"])
    for n, r, ok in ((15, [3, 5], 1), (15, [5, 3], 1), (16, [3, 5], 0), (14, [3, 5], 0), (3, [3], 0), (1, [], 0), (9, [3, 3], 0),
            (6, [2, 3], 0), (3, [1, 3], 0), (0, [0, 3], 0), (27, [3, 9], 0), (12, [3, 4], 0), (105, [3, 5, 7], 1),
            (75, [5, 3, 5], 0), (135, [3, 5, 9], 0)):
        line("Factors", [n] + r, [ok])
    for r in [3, 5], [5, 11], [3, 5, 11]:
        for e in list(range(1, 9)) + list(range(math.prod(r) - 3, math.prod(r) + 3)):
            ok = 3 <= e < math.prod(r) and math.gcd(e, math.lcm(*(p - 1 for p in r))) == 1
            line("PublicKey.Fits", [math.prod(r), e] + r, [int(ok)])

def keys():
    """A valid key with each number changed in turn, also by a multiple of its modulus."""
    r, e, d = [11, 17, 23, 5, 29], 3, 4107
    n, lam = math.prod(r), math.lcm(*(p - 1 for p in r))
    K = r[:2] + [d % 10, d % 16, pow(17, -1, 11)] + sum(([p, d % (p - 1), pow(math.prod(r[:i]), -1, p)] for i, p in enumerate(r) if i > 1), [])
    line("n", K, [n])
    fits = lambda K, ok, r=r: line("PrivateKey.Fits", [n, e, len(r)] + r + K, [int(ok)])
    encode = lambda v, numbers, rest: tlv(0x30, integer(v), *map(integer, numbers), *rest)
    infos = lambda K: tlv(0x30, *(tlv(0x30, *map(integer, K[i:i + 3])) for i in range(5, len(K), 3)))
    for d1 in d, d + 1, d + lam, d + lam // 2, d + (n - d) // lam * lam, d + (n - d) // lam * lam + lam:
        fits([n, d1], d1 < n and e * d1 % lam == 1)
    fits([n + 1, d], False), fits([n - 1, d], False), fits(K, True), fits(K, False, r[1::-1] + r[2:]), fits(K, False, r[:4])
    line("PrivateKey.Fits", [15, 3, 2, 3, 5, 15, 15], [0])
    line("RSAPrivateKey.Consistent", [x(encode(1, [n, e, d] + K[:5], [infos(K)]))], [1])
    for i, m in {2: 10, 3: 16, 4: 11, 6: 22, 7: 23, 9: 4, 10: 5, 12: 28, 13: 29}.items():
        for delta in 1, -1, m, -m, m - K[i], m + 1 - K[i], -K[i]:
            L = K[:i] + [K[i] + delta] + K[i + 1:]
            if L[i] > 0:
                fits(L, delta == m and i in (6, 9, 12))  # 3.2 sets no upper bound on d_i
            line("RSAPrivateKey.Consistent", [x(encode(1, [n, e, d] + L[:5], [infos(L)]))], [0])
    # With the prime 3, an exponent or coefficient can meet its congruence at its bound.
    for K2, ok in ([3, 5, 1, 3, 2], 1), ([3, 5, 3, 3, 2], 0), ([5, 3, 3, 1, 2], 1), ([5, 3, 3, 3, 2], 0):
        line("PrivateKey.Fits", [15, 3, 2] + K2[:2] + K2, [ok])
    for c in range(0, n, 9973):
        line("RSADP", [c] + K, [pow(c, d, n)]), line("RSASP1", [c] + K, [pow(c, d, n)])
    whole = [n, e, d] + K[:5]
    for v, rest in itertools.product((-1, 0, 1, 2), ([], [tlv(0x30)], [infos(K[:8])], [infos(K)], [infos(K)] * 2, [integer(1)],
            [tlv(0x30, integer(1))], [tlv(0x30, tlv(0x30, integer(1), integer(2)))], [tlv(0x30, tlv(0x30, *map(integer, K[:4])))])):
        others = [] if not rest else K[5:8] if rest == [infos(K[:8])] else K[5:] if rest == [infos(K)] else None
        ok = others is not None and v == bool(others)
        line("RSAPrivateKey", [x(encode(v, whole, rest))], [v] + whole + others if ok else ["fail"])
    line("RSAPrivateKey", [x(encode(0, whole[:7], []))], ["fail"])
    for i, bad in itertools.product(range(11), (0, -1)):
        L = (whole + K[5:8])[:i] + [bad] + (whole + K[5:8])[i + 1:]
        part = lambda *j: ["fail"] if i in j else [L[k] for k in j]
        line("RSAPrivateKey.keys", [x(encode(1, L[:8], [infos(L[3:])]))], part(0, 1) + part(0, 2) + part(*range(3, 11)))
    for a, b in itertools.product((-1, 0, 1), repeat=2):
        X = tlv(0x30, integer(a), integer(b))
        line("RSAPublicKey", [x(X)], [a, b]), line("RSAPublicKey.key", [x(X)], [a, b] if a == b == 1 else ["fail"])
    for X in "3000 3003020101 3009020101020101020101 3106020101020101 30060201010401 01 300602010102010100 30060201010201010500".split():
        line("RSAPublicKey", ["x" + X], ["fail"])

def der():
    for i in 0, 1, -1, 127, 128, -128, -129, 255, 256, -256, -257, 32767, 32768, -32768, -32769:
        line("INTEGER", [x(integer(i))], [i])
    for X in """0200 02020001 0202ff80 0202007f 02810101 0282000101 028001 02 0201 020201 02010100 020101020101 0500 220101
            420101 0281 02ff01""".split() + [""]:
        line("INTEGER", ["x" + X], ["fail"])
    for X, arcs in ("060100", [0, 0]), ("060127", [0, 39]), ("060128", [1, 0]), ("06014f", [1, 39]), ("060150", [2, 0]), \
            ("060178", [2, 40]), ("06017f", [2, 47]), ("06028100", [2, 48]), ("0603813403", [2, 100, 3]), ("06032a7f00", [1, 2, 127, 0]), \
            ("06042aff7f01", [1, 2, 16383, 1]), ("06042a818000", [1, 2, 16384]):
        line("OID", ["x" + X], arcs)
    for X in "0600 060180 06022a81 06032a8001 06028001 020100 2603060100".split():
        line("OID", ["x" + X], ["fail"])
    # What is read, given in its DER encoding.
    for X, Y in ("", ""), ("05000500", "05000500"), ("050101", "0500"), ("a0020500", "a0020500"), ("be020500", "be020500"), \
            ("bf020500", None), ("9f020500", None), ("a000", None), ("a00405000500", None), ("3000", "3000"), ("0400", "0400"), \
            ("30020400", "30020400"), ("30020100", None), ("3080", "3000"), ("0481017f", "04017f"), ("04820001", None), \
            ("04810001", None), ("0481", None), ("2400", None), ("0300", None), ("047f" + "00" * 127,) * 2, \
            ("048180" + "00" * 128,) * 2, ("04820100" + "00" * 256,) * 2, ("048180" + "00" * 127, None), ("0200", "020100"), \
            ("06022a81", "06012a"), ("a1053003020101", "a1053003020101"):
        line("read", ["x" + X], ["fail" if Y is None else "x" + Y])

def identifiers():
    sha1, other = hash_id("SHA-1"), h("0609608648016503040208")
    mgf1, source = (lambda a: tlv(0x30, pkcs1(8), a)), (lambda L: tlv(0x30, pkcs1(9), tlv(4, L)))
    for name, X in dict(sha1=sha1, mgf1SHA1=mgf1(sha1), pSpecifiedEmpty=source(b""), trailerFieldBC=integer(1)).items():
        line(name, [], [x(X)])
    line("RSAES-OAEP-params-defaults", [], ["x3000"]), line("RSASSA-PSS-params-defaults", [], ["x3000"])
    for oid, p in itertools.product([*OIDS.values(), MD2, MD5, other, pkcs1(8)], ("", "0500", "0400", "05000500")):
        X, ok = tlv(0x30, oid, h(p)), oid in OIDS.values() and p in ("", "0500")
        line("HashAlgorithm", [x(X)], [x(oid), int(p != "")] if ok else ["fail"])
        line("MaskGenAlgorithm", [x(mgf1(X))], [x(oid), int(p != "")] if ok else ["fail"])
        ok = ok or oid in (MD2, MD5) and p == "0500"
        line("DigestAlgorithm", [x(X)], [x(oid), int(p != "")] if ok else ["fail"])
        line("DigestInfo", [x(tlv(0x30, X, tlv(4, b"a")))], [x(oid), int(p != ""), "x61"] if ok else ["fail"])
    for X in tlv(0x30, sha1), tlv(0x30, sha1, b"\5\0"), tlv(0x30, tlv(4), sha1), tlv(0x30, sha1, tlv(4), tlv(4)):
        line("DigestInfo", [x(X)], ["fail"])
    line("hashFunction", [x(other)], ["fail"]), line("signatureAlgorithm", [x(other)], ["fail"])
    for X in tlv(0x30, pkcs1(8)), tlv(0x30, pkcs1(9), sha1), tlv(0x30, pkcs1(8), b"\5\0"):
        line("MaskGenAlgorithm", [x(X)], ["fail"])
    line("PSourceAlgorithm", [x(source(b"ab"))], ["x6162"])
    for X in tlv(0x30, pkcs1(9)), tlv(0x30, pkcs1(8), tlv(4)), tlv(0x30, pkcs1(9), b"\5\0"):
        line("PSourceAlgorithm", [x(X)], ["fail"])
    for i in -1, 0, 1, 2, 0xbc:
        line("TrailerField", [x(integer(i))], [1] if i == 1 else ["fail"])
    for a, p in itertools.product(range(18), ("", "0500", "3000", "0400")):
        S = [x(OIDS["SHA-1"]), 1] * 2
        ok = {"0500": a in (1, 2, 4, 5, 11, 12, 13, 14, 15, 16) and [x(pkcs1(a))], "0400": a == 9 and [9, "x"],
              "3000": {7: S + ["x"], 10: S + [20, 1]}.get(a)}.get(p)
        line("PKCS1Algorithm", [x(tlv(0x30, pkcs1(a), h(p)))], ok or ["fail"])
    # Each component is absent, equal to its default (which DER forbids) or different. SHA-1 without
    # parameters is not the default value.
    bare, S, T = hash_id("SHA-1", False), x(OIDS["SHA-1"]), x(OIDS["SHA-256"])
    hashes = [(None, [S, 1]), (sha1, None), (bare, [S, 0]), (hash_id("SHA-256"), [T, 1])]
    for op, rest in ("RSAES-OAEP-params", [[(None, ["x"]), (source(b""), None), (source(b"\0"), ["x00"])]]), \
            ("RSASSA-PSS-params", [[(None, [20]), (integer(20), None), (integer(0), [0]), (integer(-1), [-1]), (integer(21), [21])],
                                   [(None, [1]), (integer(1), None), (integer(2), None)]]):
        for parts in itertools.product(hashes, [(a and mgf1(a), b) for a, b in hashes], *rest):
            fields = [tlv(0xA0 + i, a) for i, (a, _) in enumerate(parts) if a]
            ok = all(b for _, b in parts)
            line(op, [x(tlv(0x30, *fields))], sum((b for _, b in parts), []) if ok else ["fail"])
            if ok and len(fields) > 1:
                line(op, [x(tlv(0x30, *fields[::-1]))], ["fail"])
        for X in tlv(0xA0, bare) * 2, bare, tlv(0xA4, integer(1)), tlv(0xA1, bare), tlv(0xA0, mgf1(bare)), tlv(0xA2, bare), b"\xa0" + bare[1:]:
            line(op, [x(tlv(0x30, X))], ["fail"])
    line("RSAES-OAEP-params", [x(tlv(0x30, tlv(0xA3, source(b"a"))))], ["fail"])
    line("PSS-options", [x(tlv(0x30, tlv(0xA2, integer(-1))))], ["fail"])

def schemes():
    """Limits on lengths, with a hash function that gives one zero octet and takes fewer than ten."""
    table = lambda op, args, result, L=1, top=10: line(op + "-table", [L, L, top, len(args)] + args, result)
    for seed, n, ok in (b"abcde", 3, 1), (b"abcdef", 3, 0), (b"", 0, 1), (b"", 2**32 + 1, 0):
        table("MGF1", [x(seed), n], [x(bytes(n)) if ok else "fail"])
    for n in 0, 1, 19, 20, 21, 40, 41, 5121:
        line("MGF1-SHA-1", ["x61", n], [x(b"".join(hashlib.sha1(b"a" + i.to_bytes(4, "big")).digest() for i in range(257))[:n])])
    for emBits in range(8, 42):
        for sLen in 0, 1, 2:
            emLen = (emBits + 7) // 8
            DB = bytes(max(emLen - sLen - 3, 0)) + b"\1" + b"\xff" * sLen
            EM = bytes([DB[0] & 255 >> 8 * emLen - emBits]) + DB[1:] + b"\0\xbc"
            table("EMSA-PSS-ENCODE", [sLen, "x", emBits, x(b"\xff" * sLen)], [x(EM) if emLen >= sLen + 3 and sLen < 2 else "fail"], top=11)
    for M, salt, ok in (bytes(9), "x", 1), (bytes(10), "x", 0), (b"", "fail", 0):
        table("EMSA-PSS-ENCODE", [0, x(M), 23, salt], ["x0100bc" if ok else "fail"])
    table("EMSA-PKCS1-ENCODE", [x(MD5), x(bytes(9)), 30], ["x0001" + "ff" * 8 + "003011300c06082a864886f70d020505000401" + "00"])
    table("EMSA-PKCS1-ENCODE", [x(MD5), x(bytes(10)), 30], ["fail"])
    # With d = 1 the decryption primitive does nothing, and the masks are zero.
    for C, L, M in ("00000001", "", "x"), ("00000001", "00" * 9, "x"), ("00000001", "00" * 10, "fail"), ("000001", "", "fail"), \
            ("01000001", "", "fail"), ("00000101", "", "fail"), ("00000002", "", "fail"), ("00000000", "", "fail"), \
            ("00070001", "", "x"), ("000000000107", "", "x07"), ("000000010001", "", "x0001"), ("000000020107", "", "fail"):
        table("OAEP-DECRYPT", ["x" + C, "x" + L, 256**(len(C) // 2) - 1, 1], [M])
    for C in "000001", "0000000001", "ffffffff":
        table("OAEP-DECRYPT", ["x" + C, "x", 2**32 - 1, 1], ["fail"])
    for C, M in ("0002" + "01" * 8 + "00", "x"), ("0002" + "01" * 7 + "00", "fail"), ("0002" + "01" * 7 + "0007", "fail"), \
            ("0002" + "ff" * 8 + "000007", "x0007"), ("0102" + "01" * 8 + "00", "fail"), ("0001" + "01" * 8 + "00", "fail"), \
            ("0003" + "01" * 8 + "00", "fail"), ("0002" + "01" * 9, "fail"), ("0002" + "01" * 9 + "00", "x"):
        line("PKCS1-DECRYPT", ["x" + C, 256**(len(C) // 2) - 1, 1], [M])
    for C in "02" + "01" * 8 + "00", "000002" + "01" * 8 + "00", "ff" * 11:
        line("PKCS1-DECRYPT", ["x" + C, 2**88 - 1, 1], ["fail"])
    EM = "0001" + "ff" * 8 + "003011300c06082a864886f70d02050500040100"
    for k, S, M, result in (30, EM, "", 1), (30, EM[2:], "", 0), (30, "00" + EM, "", 0), (30, "ff" * 30, "", 0), (30, EM, "00" * 10, "fail"), \
            (29, EM[2:], "", "fail"), (29, EM, "", 0), (30, EM[:-1] + "1", "", 0), (30, "ff" * 30, "00" * 10, 0):
        table("PKCS1-VERIFY", [x(MD5), 256**k - 1, 1, "x" + M, "x" + S], [result])
    table("PKCS1-SIGN", [x(MD5), "x", 256**30 - 1, 1], ["x" + EM]), table("PKCS1-SIGN", [x(MD5), "x", 256**29 - 1, 1], ["fail"])

{"text": text, "openssl": openssl, "edges": lambda: (numbers(), keys(), der(), identifiers(), schemes())}[sys.argv[1]]()
