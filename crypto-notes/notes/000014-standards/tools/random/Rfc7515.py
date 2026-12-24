#!/usr/bin/env python3
"""Rfc7515.py SEED COUNT: JWS on random inputs. Signatures, hashes, base64, UTF-8 and JSON are from the package
cryptography and from Python. Headers and serializations are composed as the text says."""
import base64, hashlib, hmac, json, os, random, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "convert"))
from Rfc7515 import b64, create, text, unb64, validate, x
rng = random.Random(int(sys.argv[1]))
some = lambda n=40: rng.randbytes(rng.randrange(n))
KEY = {"kty": "oct", "k": b64(rng.randbytes(32))}
NAMES = "alg jku jwk kid x5u x5c x5t x5t#S256 typ cty crit".split()

def signature(payload, protected, header=None, raw=None):
    """The members for one HS256 value. raw replaces the octets of the protected header."""
    encoded = "" if protected is None else b64(text(protected).encode() if raw is None else raw)
    s = {"protected": encoded} if protected is not None else {}
    s |= {"header": header} if header is not None else {}
    return s | {"signature": b64(hmac.digest(unb64(KEY["k"]), f"{encoded}.{b64(payload)}".encode(), "sha256"))}

general = lambda payload, *s, **more: text({"payload": b64(payload), "signatures": list(s), **more})
flattened = lambda payload, s, **more: text({"payload": b64(payload), **s, **more})
compact = lambda payload, s: f"{s['protected']}.{b64(payload)}.{s['signature']}"
pairs = lambda *p: "{" + ",".join(f"{text(n)}:{text(v)}" for n, v in p) + "}"
HS = {"alg": "HS256"}

def notation():
    points = [rng.choice([0, 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10ffff]) for _ in range(5)]
    s = "".join(map(chr, points)).encode()
    print(f"UTF8 {x(points)} => {x(s)}\nUTF8.decode {x(s)} => {' '.join(map(str, points))}")
    for bad in b"\xc0\x80", b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xe2\x82", b"\xff":
        print(f"UTF8.decode {x(s + bad)} => fail")
    X = some()
    s = b64(X)
    print(f"BASE64URL {x(X)} => {x(s)}\nBASE64URL.decode {x(s)} => {x(X)}\nASCII {x(s)} => {x(s)}")
    for bad in s + "=", s + "==", s + "A" * (1 + -len(s) % 4), s + "+AAA", "/AAA" + s, s + "\n", " " + s, "AA==", "AAA=", "AB", "AAB":
        print(f"BASE64URL.decode {x(bad)} => fail")
    for n in range(len(X), len(X) + 4):
        print(f"padding {n} => {x(['', None, '==', '='][n % 4])}\nsized {n} {x(X + b'a')} => {x(X + b'a' if n == len(X) + 1 else None)}")
    for header in None, "", '{"a":"\u00e9"}':
        print(f"JWS_Signing_Input {x(header, X)} => {x(b64((header or '').encode()) + '.' + s)}")
    chain = [some() for _ in range(rng.randrange(1, 4))]
    value = text([base64.b64encode(c).decode() for c in chain])
    print(f"x5c {x(chain)} => {x(value)}\nx5c.chain {x(value)} => {x(*chain)}")
    print(f"x5t {x(X)} => {x(text(b64(hashlib.sha1(X).digest())), text(b64(hashlib.sha256(X).digest())))}")

def fixed():
    print(f"registered => {x(*NAMES)}")
    print(*(f"StringOrURI {x(uri, s)} => {int(uri or ':' not in s)}" for uri in (0, 1) for s in ("a", "a:b", "9;")), sep="\n")
    for n in "kid", "jku", "x5u", "typ", "cty":
        print(f"{n} {x({n: 'a'})} => {x('a')}\n{n} {x({n: 1})} => fail\n{n} {x({'a': 1})} => ")
    twice = '{"jwk":{"a":1,"a":1}}'
    print(f"jwk {x({'jwk': KEY})} => {x(KEY)}\njwk {x({'jwk': 'a'})} => fail\njwk {x(twice)} => fail\njwk {x({'a': 1})} => ")
    for only, used, good in (0, ["jku", "kid"], 0), (1, ["kid"], 1), (0, ["jku"], 1), (0, [], 1):
        print(f"PermittedTrust {x(only, used, {'kid': 'a'})} => {good}")
    print(f"mustUnderstand => {x('alg', 'crit')}\nidentifying => {x(*NAMES[1:8])}")
    for uri in 0, 1:
        print(*(f"PermittedAlg {x(uri, h)} => {good}" for h, good in (({"alg": "a"}, 1), ({"alg": "a:b"}, uri), ({"alg": 1}, 0), ({}, 0))), sep="\n")
        print(*(f"RecommendedName {x(['a'], uri, n)} => {x(uri or n == 'a', not uri and n != 'a')}" for n in "ab"), sep="\n")
        print(*(f"RecommendedIdentification {x(uri, {n: 1})} => {int(uri or n in NAMES[1:8])}" for n in NAMES), sep="\n")
        for name, good in ("kid", 1), ("KID", uri), ("Kid", uri), ("kix", 1), ("a", uri):
            print(f"PermittedCase {x(uri, ['kid', 'A'], name)} => {good}")
    for header, jwk in ({"kid": "a"}, {"kid": "a"}), ({"kid": "a"}, {"kid": "A"}), ({"kid": "a"}, {}), ({}, {"kid": "a"}), ({}, {}), \
            ({"kid": 1}, {"kid": 1}):
        print(f"kid.agrees {x(header, jwk)} => {int(header == jwk == {'kid': 'a'})}")
    print(f"x5c.read {x({'x5c': ['AA==', 'AQ==']})} => x00 x01\nx5c.read {x({'x5c': []})} => fail\nx5c.read {x({'a': 1})} => ")
    for n, size in ("x5t", 20), ("x5t#S256", 32):
        print(*(f"{n}.read {x({n: b64(bytes(k))})} => {x(bytes(k) if k == size else None)}" for k in (size - 1, size, size + 1)), sep="\n")
        print(f"{n}.read {x({n: 1})} => fail\n{n}.read {x({'a': 1})} => ")
    typed = dict.fromkeys(NAMES[1:10], "a") | {"jwk": KEY, "x5c": ["AA=="], "x5t": b64(bytes(20)), "x5t#S256": b64(bytes(32))}
    print(f"PermittedTypes {x(typed)} => 1\nPermittedTypes {x({})} => 1")
    print(*(f"PermittedTypes {x(typed | {n: 1})} => {int(n not in typed)}" for n in NAMES), sep="\n")
    for more in {}, {"protected": "a"}, {"header": HS}, {"protected": "a", "header": HS}:
        print(f"PermittedHeaders {x(more | {'signature': ''})} => {int(more != {})}")
    for required, succeeded, good in ([], [], 0), ([], [0], 0), ([], [0, 1], 1), ([0], [0, 1], 0), ([1], [0, 1], 1), ([0, 1], [1, 1], 1), \
            ([0, 1], [1, 0], 0), ([1], [1], 0):
        print(f"PermittedAcceptance {x(required, succeeded)} => {good}")
    print(*(f"RecommendedShort {x(chr(0xe9) * n)} => {int(n <= 8)}" for n in (7, 8, 9)), sep="\n")
    for locations, good in ([], 0), (["JWS"], 1), (["JWE"], 1), (["JWE", "JWS"], 1), (["JWS", "JWK"], 0):
        print(f"RecommendedLocations {x(locations)} => {good}")
    print(*(f"Serialization.mediaType {s} => {x('application/jose' + '+json' * (s > 0))}" for s in range(3)), sep="\n")
    print(f"AlgProtected {x(HS)} => 1\nAlgProtected {x({'a': 1})} => 0")
    print(*(f"AlgMatched {x(h, f)} => {int(h == HS and f == 'HS256')}" for h in (HS, {}) for f in ("HS256", "HS384")), sep="\n")
    print("RecommendedEntropy 127 => 0\nRecommendedEntropy 128 => 1\nRecommendedEntropy 129 => 1")
    for bad in '["-w=="]', '["AA"]', '["AB=="]', '[1]', '"AA=="', "{}", "[]":
        print(f"x5c.chain {x(bad)} => fail")
    for full, short in ("application/example", "example"), ('application/example;part="1/2"',) * 2, ("text/plain",) * 2, \
            ("application/", ""), ("application//",) * 2, ("Application/a",) * 2:
        print(f"shorten {x(full)} => {x(short)}\nmediaType {x(short)} => {x(full)}")
    print(f"shorten {x('example')} => {x('example')}\nshorten {x('an application')} => {x('an application')}")
    for t in ' {"a" : [1, -0, 2.5, 1e3, true, false, null, "\\u0073\\ud834\\udd1e\\n\\/"], "b":{}} ', "[]", '"\u00e9"', "-12":
        print(f"parse {x(t)} => {x(text(json.loads(t, parse_float=lambda s: '#' + s + '#')).replace(chr(34) + '#', '').replace('#' + chr(34), ''))}")
    for t in '{"tag":"value"}ABCD', "", "01", "[1,]", '{"a"}', '"\\ud834"', '"\n"', "nul", "{'a':1}", "1.", "+1":
        print(f"parse {x(t)} => fail")
    for value, good in ("\x7f", 1), ("a\x80", 0), ("\u0141", 0), ("", 1), (1, 0):
        print(f"alg {x({'alg': value})} => {x(value if good else None)}")
    print(f"JOSE_Header {x({'a': 1}, {'b': 2})} => {x({'a': 1, 'b': 2})}\nJOSE_Header {x({'a': 1}, {'a': 2})} => fail")
    print(f"JOSE_Header {x(pairs(('a', 1), ('a', 1)), {})} => fail\nJOSE_Header {x({}, {})} => {x({})}")
    # The list, the other members, whether it is unprotected, and the verdicts of a producer and of recipients.
    for crit, more, unprotected, produced, lenient in [
            (["exp"], {"exp": 1}, 0, 1, 1), (["exp", "nbf"], {"exp": 1, "nbf": 1}, 0, 1, 1), (["exp"], {"exp": 1}, 1, 0, 1),
            (["exp", "exp"], {"exp": 1}, 0, 0, 1), ([], {}, 0, 0, 1), (["exp"], {}, 0, 0, 1), (["alg"], {}, 0, 0, 1),
            (["exp", "alg"], {"exp": 1}, 0, 0, 1), (["exp", "x"], {"exp": 1, "x": 1}, 0, 1, 0), (["x"], {}, 0, 0, 0),
            (["exp"], {"exp": None}, 0, 1, 0), ("exp", {"exp": 1}, 0, 0, 0), ([1], {}, 0, 0, 0), (None, {}, 0, 0, 0)]:
        header = {**HS, "crit": crit, **more}
        outer = {"crit": crit} if unprotected else {"y": 1}
        print(f"crit.produce {x(NAMES, header, outer)} => {produced}")
        for strict in 0, 1:
            good = lenient and (produced or not strict)
            print(f"crit.process {x(strict, ['exp', 'nbf'], NAMES, header, outer)} => {int(good)}")
            s = signature(b"p", {n: v for n, v in header.items() if n not in outer}, outer)
            print(validate(flattened(b"p", s), [KEY], (b"p", 1) if good else None, 2, strict=strict, understood=["exp", "nbf"]))
            print(validate(general(b"p", signature(b"p", HS), s), [KEY], (b"p", "11") if good else None, 1, strict=strict, understood=["exp", "nbf"]))
        line = create(flattened(b"p", s), [KEY], 2)
        print(line if produced else line.split("=>")[0] + "=> fail")
    print(f"crit.produce {x(NAMES, HS, {})} => 1\ncrit.process {x(1, [], NAMES, HS, {})} => 1")
    for name in NAMES[1:-1]:
        s = signature(b"", {**HS, name: 1, "crit": [name]})
        print(validate(compact(b"", s), [KEY], (b"", 1)), validate(compact(b"", s), [KEY], None, strict=True), sep="\n")

def serializations():
    p = some()
    both, only, bare = signature(p, HS, {"kid": "a"}), signature(p, HS), signature(p, None, HS)
    for jws, s, n in (compact(p, only), 0, 1), (flattened(p, both), 2, 1), (flattened(p, only), 2, 1), (flattened(p, bare), 2, 1), \
            (general(p, both, bare, only), 1, 3), (general(p, bare), 1, 1):
        print(create(jws, [KEY] * n, s), validate(jws, [KEY], (p, "1" * n), s), sep="\n")
        print(*(validate(jws, [KEY], None, other) for other in {0, 1, 2} - {s}), sep="\n")
        cut = f"{only['protected']}..{only['signature']}" if s == 0 else text({n: v for n, v in json.loads(jws).items() if n != "payload"})
        print(f"detach {x(s, jws)} => {x(cut)}\nreinsert {x(s, cut, p)} => {x(jws)}")
    forms = lambda s: [compact(p, s) if s is only else None, general(p, s), flattened(p, s)]
    for s in both, only, bare:
        for i, a in enumerate(forms(s)):
            print(*(f"JWS.convert {i} {j} {x(a)} => {x(b)}" for j, b in enumerate(forms(s)) if a), sep="\n")
    for these in (), (only, only):
        print(*(f"JWS.convert 1 {j} {x(general(p, *these))} => {x(general(p, *these) if j == 1 else None)}" for j in range(3)), sep="\n")
    print(validate(general(p), [KEY], None, 1), f"JWS.create {x(1, p, 0)} => {x(general(p))}", sep="\n")
    # Accepted: additional members, whitespace and escapes.
    for jws, s in (general(p, {**only, "more": 1}, more=1, signature=""), 1), (flattened(p, only, more=1), 2), \
            (" " + flattened(p, only) + "\n", 2), \
            (compact(p, signature(p, HS, raw=b' {"\\u0061lg" : "HS25\\u0036"}\n')), 0):
        print(validate(jws, [KEY], (p, 1), s))
    print(create(flattened(p, signature(p, {}, HS)), [KEY], 2).split("=>")[0] + "=> fail")
    # One signature fails, and the other is recorded.
    for bad in signature(p, {"a": 1}), signature(p, {"alg": 1}), signature(p, {"ALG": "HS256"}), signature(p, {"alg": "hs256"}), \
            signature(p + b"0", HS), {**only, "signature": only["signature"] + "="}, {"signature": only["signature"]}:
        print(validate(general(p, bad, only), [KEY], (p, "01"), 1), validate(general(p, only, bad), [KEY], (p, "10"), 1),
              validate(flattened(p, bad), [KEY], None, 2), sep="\n")
    # A fault in one header makes the JWS invalid.
    for bad in signature(p, HS, HS), signature(p, HS, raw=b""), signature(p, HS, raw=b"[]"), signature(p, HS, {}), signature(p, {}, HS), \
            signature(p, HS, raw=b'{"alg":"HS256","a":"\xff"}'), signature(p, HS, raw=b'{"alg":"HS256"}A'), \
            signature(p, HS, raw=b'{"alg":"HS256","alg":"HS256"}'), {**only, "protected": only["protected"] + "="}:
        print(validate(general(p, bad, only), [KEY], None, 1), validate(general(p, only, bad), [KEY], None, 1),
              validate(flattened(p, bad), [KEY], None, 2), sep="\n")
    for header, outer in (HS, HS), ({"a": 1}, {}), ({"alg": "HS"}, {}), ("[]", HS), ("{", HS), (None, {}), ({"alg": "RS256"}, {}):
        print(f"JWS.create {x(1, p, 2, HS, {}, KEY, b'', [], header, outer, KEY, b'', [])} => fail")
    # The representation is malformed.
    o = json.loads(general(p, only))
    for bad in {**o, "payload": 1}, {**o, "payload": o["payload"] + "="}, {"signatures": [only]}, {**o, "signatures": only}, \
            {**o, "signatures": [only, 1]}, {**o, "signatures": [only, {"protected": only["protected"]}]}, \
            {**o, "signatures": [only, {**only, "header": 1}]}, {**o, "signatures": [only, {**only, "protected": 1}]}, \
            {**o, "signatures": [only, {**only, "signature": 1}]}, pairs(*o.items(), ("payload", o["payload"])), \
            general(p, only, only).replace('"signature"', '"header":{"a":1,"a":1},"signature"', 1), \
            general(p, only).replace('"signature"', '"a":1,"a":1,"signature"'):
        print(validate(bad if isinstance(bad, str) else text(bad), [KEY], None, 1))
    print(validate(flattened(p, only, signatures=[only]), [KEY], None, 2), validate(text(only), [KEY], None, 2), sep="\n")
    for bad in compact(p, only) + ".", "." + compact(p, only), only["protected"] + "." + only["signature"], "", ".", "..":
        print(validate(bad, [KEY], None), f"JWS.convert 0 0 {x(bad)} => {x(bad if bad == '..' else None)}",
              f"reinsert {x(0, bad, b'')} => {x(bad if bad == '..' else None)}", sep="\n")

fixed()
for i in range(int(sys.argv[2])):
    notation()
    if i < 3:
        serializations()
