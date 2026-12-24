#!/usr/bin/env python3
"""Rfc8017Second.py SEED COUNT: vectors on random keys with two to seven primes, from Python's integers and from
the openssl command, which takes up to five primes."""
import hashlib, math, os, random, subprocess, sys, tempfile
sys.path.insert(0, os.path.join(os.path.dirname(os.path.realpath(__file__)), "..", "convert"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.realpath(__file__)), "..", "..", "..", "tools", "convert"))
from Rfc8017Second import *
rng = random.Random(int(sys.argv[1]))
os.chdir(tempfile.mkdtemp())

def openssl(*args, data=b""):
    return subprocess.run(["openssl", *map(str, args)], input=data, capture_output=True, check=True).stdout

def prime(bits, e):
    while True:
        r = rng.getrandbits(bits) | 1 << bits - 1 | 1
        if math.gcd(e, r - 1) == 1 and all(r % b and pow(b, r - 1, r) == 1 for b in (3, 5, 7, 11, 13, 17, 19, 23)):
            return r

def key(u, bits):
    e = rng.choice([3, 17, 65537])
    r = list({prime(rng.randrange(bits // 2, bits), e) for _ in range(u)})
    rng.shuffle(r)
    d = pow(e, -1, math.lcm(*(p - 1 for p in r)))
    others = [[p, d % (p - 1), pow(math.prod(r[:i]), -1, p)] for i, p in enumerate(r) if i > 1]
    numbers = [math.prod(r), e, d, r[0], r[1], d % (r[0] - 1), d % (r[1] - 1), pow(r[1], -1, r[0])]
    infos = [tlv(0x30, *(tlv(0x30, *map(integer, o)) for o in others))] * bool(others)
    return numbers, others, tlv(0x30, integer(len(infos)), *map(integer, numbers), *infos)

def algorithm(der, oid):
    """The first AlgorithmIdentifier with this identifier in an encoding."""
    i = der.index(oid) - 2
    return der[i:i + 2 + der[i + 1]]

null = lambda a, sha: int(OIDS[sha] + b"\5\0" in a or sha == "SHA-1")
SIGN = {"SHA-1": 5, "SHA-224": 14, "SHA-256": 11, "SHA-384": 12, "SHA-512": 13, "SHA-512/224": 15, "SHA-512/256": 16}
name = lambda sha: sha.replace("-", "").replace("/", "-").lower()
digest = lambda sha, M: hashlib.new(name(sha).replace("-", "_"), M).digest()
mgf1 = lambda sha, Z, n: b"".join(digest(sha, Z + i.to_bytes(4, "big")) for i in range(n // 20 + 1))[:n]

for _ in range(int(sys.argv[2])):
    numbers, others, der = key(rng.randrange(2, 8), 80)
    n, e, d = numbers[:3]
    print(*private_key(der, *numbers, others), sep="\n")
    for c in 0, 1, numbers[3], n // numbers[3], rng.randrange(n), n - 1, n, n + 1:
        for op in "RSADP", "RSASP1":
            for K in [n, d], numbers[3:] + sum(others, []):
                print(f"second.{op} {c} {join(K)} => {pow(c, d, n) if c < n else 'fail'}")
        for op in "RSAEP", "RSAVP1":
            print(f"second.{op} {n} {e} {c} => {pow(c, e, n) if c < n else 'fail'}")
    i = rng.choice([-1, 1]) * (2 ** rng.randrange(2100) + rng.randrange(-1, 2))
    print(f"second.INTEGER {x(openssl('asn1parse', '-genstr', f'INTEGER:{i:#x}', '-noout', '-out', '-'))} => {i}")
    arcs = rng.choice([[0, rng.randrange(40)], [1, rng.randrange(40)], [2, rng.randrange(300)]])
    arcs += [128 ** rng.randrange(12) + rng.randrange(-1, 2) for _ in range(rng.randrange(5))]
    print(f"second.OID {x(openssl('asn1parse', '-genstr', 'OID:' + '.'.join(map(str, arcs)), '-noout', '-out', '-'))} => {join(arcs)}")

    numbers, others, der = key(u := rng.randrange(2, 6), 2600 // u)
    open("key", "wb").write(der)
    der = openssl("rsa", "-inform", "DER", "-in", "key", "-traditional", "-outform", "DER")
    n, e, d = numbers[:3]
    K, k = join(numbers[3:] + sum(others, [])), (n.bit_length() + 7) // 8
    print(*private_key(der, *numbers, others), sep="\n")
    print(f"second.RSAPublicKey.key {x(openssl('rsa', '-inform', 'DER', '-in', 'key', '-RSAPublicKey_out', '-outform', 'DER'))} => {n} {e}")
    sha, mgf = rng.choice(list(OIDS)), rng.choice(list(OIDS))
    L, M, sLen = rng.randbytes(rng.choice([0, 1, 30])), rng.randbytes(rng.randrange(30)), rng.choice([0, 19, 20, 21, 64])
    option = lambda flag, **o: [y for p in o.items() if p[1] != "" for y in (flag, "%s:%s" % p)]
    use = lambda op, data, **o: openssl("pkeyutl", op, "-keyform", "DER", "-inkey", "key", *option("-pkeyopt", **o), data=data)
    c = rng.randrange(n)
    print(f"second.RSADP {c} {K} => {int.from_bytes(use('-decrypt', c.to_bytes(k, 'big'), rsa_padding_mode='none'), 'big')}")
    print(f"second.PKCS1-DECRYPT {x(use('-encrypt', M))} {K} => {x(M)}")
    oaep = dict(rsa_padding_mode="oaep", rsa_oaep_md=name(sha), rsa_mgf1_md=name(mgf), rsa_oaep_label=L.hex())
    C = use("-encrypt", M, **oaep)
    S = use("-sign", digest(sha, M), digest=name(sha))
    print(f"second.PKCS1-SIGN-{sha} {x(OIDS[sha])} {x(M)} {K} => {x(S)}")
    print(f"second.PKCS1-VERIFY-{sha} {x(OIDS[sha])} {n} {e} {x(M)} {x(S)} => 1")
    pss = dict(rsa_padding_mode="pss", rsa_mgf1_md=name(mgf), rsa_pss_saltlen=sLen)
    S = use("-sign", digest(sha, M), digest=name(sha), **pss)
    hLen, emLen = len(digest(sha, M)), (n.bit_length() + 6) // 8
    EM = pow(int.from_bytes(S, "big"), e, n).to_bytes(emLen, "big")
    DB = bytes(a ^ b for a, b in zip(EM, mgf1(mgf, EM[-hLen - 1:-1], emLen - hLen - 1)))
    # Algorithm identifiers from certificates and an enveloped message.
    certify = lambda *o: openssl("req", "-x509", "-keyform", "DER", "-key", "key", "-subj", "/CN=a", "-" + name(sha), *o)
    a = algorithm(certify("-outform", "DER", *option("-sigopt", **pss)), pkcs1(10))
    print(f"second.PKCS1Algorithm {x(a)} => {x(OIDS[sha])} {null(a, sha)} {x(OIDS[mgf])} {null(a, mgf)} {sLen} 1")
    print(f"second.PSS-options {x(a[13:])} => {x(digest(sha, b'a'))} {x(mgf1(mgf, b'a', 70))} {sLen}")
    print(f"second.PSS-SIGN {x(a[13:])} {x(M)} {x(DB[len(DB) - sLen:])} {K} => {x(S)}")
    print(f"second.PKCS1Algorithm {x(algorithm(certify('-outform', 'DER'), pkcs1(SIGN[sha])))} => {x(pkcs1(SIGN[sha]))}")
    open("cert", "wb").write(certify())
    a = algorithm(openssl("cms", "-encrypt", "-aes128", "-recip", "cert", *option("-keyopt", **oaep), "-outform", "DER"), pkcs1(7))
    print(f"second.PKCS1Algorithm {x(a)} => {x(OIDS[sha])} {null(a, sha)} {x(OIDS[mgf])} {null(a, mgf)} {x(L)}")
    print(f"second.OAEP-options {x(a[13:])} => {x(digest(sha, b'a'))} {x(mgf1(mgf, b'a', 70))} {x(L)}")
    print(f"second.OAEP-DECRYPT {x(a[13:])} {x(der)} 2 {x(C)} => {x(M)}")
