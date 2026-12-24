#!/usr/bin/env python3
"""Fips205.py SEED COUNT: vectors on random inputs. The hash functions are compared with hashlib. No outside
implementation exposes the inner functions or takes other parameters, so these are computed here in another form:
addresses as tuples of integers, digits from one large integer, and trees level by level."""
import hashlib, hmac, random, sys
rng = random.Random(int(sys.argv[1]))  # Python's Mersenne Twister
show = lambda v: "x" + v.hex() if isinstance(v, bytes) else "fail" if v is None or v is False else str(int(v))
be, up = lambda x, n: (x % 256**n).to_bytes(n, "big"), lambda x, y: -(-x // y)
num = lambda s: int.from_bytes(s, "big")
digits = lambda s, b, l: [num(s) >> 8 * len(s) - b * (i + 1) & 2**b - 1 for i in range(l)]
sha = lambda name, s: hashlib.new(name, s).digest()
mgf1 = lambda name, s, l: b"".join(sha(name, s + be(i, 4)) for i in range(l // 32 + 1))[:l]
address = lambda layer, tree, kind, x, y, z: be(layer, 4) + be(tree, 12) + be(kind, 4) + be(x, 4) + be(y, 4) + be(z, 4)
short = lambda A: A[3:4] + A[8:16] + A[19:]
PH = {1: "sha256", 2: "sha384", 3: "sha512", 4: "sha224", 7: "sha3_224", 8: "sha3_256", 9: "sha3_384", 10: "sha3_512"}

def line(op, args, *out):
    print(op, *map(show, args), "=>", *map(show, out))

def switch(arc, M):
    d = sha(PH[arc], M) if arc in PH else hashlib.shake_128(M).digest(32) if arc == 11 else hashlib.shake_256(M).digest(64)
    return bytes.fromhex("06096086480165030402") + bytes([arc]), d

def valid(n, h, d, a, k, lg):
    return (n in (16, 24, 32) and 0 < lg <= 32 and 8 * n % lg == 0 and 0 < d <= 2**32 and h % d == 0
            and h - h // d <= 96 and h // d <= 32 and k * 2**a <= 2**32)

class Set:
    def __init__(s, family, *values):
        s.family, s.values = family, values
        s.n, s.h, s.d, s.a, s.k, s.lg = values
        s.hp, s.w, s.len1 = s.h // s.d, 2**s.lg, 8 * s.n // s.lg
        s.len2 = next(i for i in range(99) if s.w**i > s.len1 * (s.w - 1))
        s.len, s.cut = s.len1 + s.len2, (up(s.k * s.a, 8), up(s.h - s.hp, 8), up(s.hp, 8))
        s.m, s.big = sum(s.cut), "sha256" if s.n == 16 else "sha512"

    def line(s, op, args, *out):
        line(f"{s.family}.{op}", list(s.values) + args, *out)

    def tweak(s, p, A, M, big=False):
        if s.family == "SHAKE":
            return hashlib.shake_256(p + A + M).digest(s.n)
        name = s.big if big else "sha256"
        return sha(name, p.ljust(hashlib.new(name).block_size, b"\0") + short(A) + M)[:s.n]

    def prf_msg(s, key, r, M):
        return hashlib.shake_256(key + r + M).digest(s.n) if s.family == "SHAKE" else hmac.digest(key, r + M, s.big)[:s.n]

    def h_msg(s, R, p, root, M):
        if s.family == "SHAKE":
            return hashlib.shake_256(R + p + root + M).digest(s.m)
        return mgf1(s.big, R + p + sha(s.big, R + p + root + M), s.m)

    def chain(s, X, i, steps, p, A):
        for j in range(i, i + steps):
            X = s.tweak(p, A[:28] + be(j, 4), X)
        return X

    def msg(s, M):
        v = digits(M, s.lg, s.len1)
        c = sum(s.w - 1 - x for x in v)
        return v + [c // s.w**i % s.w for i in reversed(range(s.len2))]

    def chains(s, start, at, to, p, layer, tree, pair):
        return b"".join(s.chain(X, i, j - i, p, address(layer, tree, 0, pair, c, 0))
                        for c, (X, i, j) in enumerate(zip(start, at, to)))

    def wots(s, to, sk, p, *place):
        return s.chains([s.tweak(p, address(*place[:2], 5, place[2], c, 0), sk) for c in range(s.len)], [0] * s.len, to, p, *place)

    def wots_pk(s, ends, p, layer, tree, pair):
        return s.tweak(p, address(layer, tree, 1, pair, 0, 0), ends, True)

    def wots_from(s, sig, M, p, *place):
        return s.wots_pk(s.chains(s.parts(sig), s.msg(M), [s.w - 1] * s.len, p, *place), p, *place)

    def parts(s, X):
        return [X[i:i + s.n] for i in range(0, len(X), s.n)]

    def levels(s, leaves, height, p, prefix):
        """All nodes by height, for leaves numbered from 0."""
        out = [leaves]
        for z in range(1, height + 1):
            out.append([s.tweak(p, prefix + be(z, 4) + be(i, 4), out[-1][2 * i] + out[-1][2 * i + 1], True)
                        for i in range(len(out[-1]) // 2)])
        return out

    def climb(s, node, i, auth, p, prefix):
        for z, other in enumerate(auth):
            node = s.tweak(p, prefix + be(z + 1, 4) + be(i >> z + 1, 4), other + node if i >> z & 1 else node + other, True)
        return node

    def xmss(s, sk, p, layer, tree):
        leaves = [s.wots_pk(s.wots([s.w - 1] * s.len, sk, p, layer, tree, i), p, layer, tree, i) for i in range(2**s.hp)]
        return s.levels(leaves, s.hp, p, address(layer, tree, 2, 0, 0, 0)[:24])

    def xmss_sign(s, M, sk, i, p, layer, tree):
        nodes = s.xmss(sk, p, layer, tree)
        return s.wots(s.msg(M), sk, p, layer, tree, i) + b"".join(nodes[z][i >> z ^ 1] for z in range(s.hp)), nodes[-1][0]

    def xmss_from(s, i, sig, M, p, layer, tree):
        leaf = s.wots_from(sig[:s.len * s.n], M, p, layer, tree, i)
        return s.climb(leaf, i, s.parts(sig[s.len * s.n:]), p, address(layer, tree, 2, 0, 0, 0)[:24])

    def places(s, tree, leaf):
        i = tree << s.hp | leaf
        return [(i >> s.hp * j & 2**s.hp - 1, j, i >> s.hp * (j + 1)) for j in range(s.d)]

    def ht_sign(s, M, sk, p, tree, leaf):
        out = b""
        for i, layer, t in s.places(tree, leaf):
            sig, M = s.xmss_sign(M, sk, i, p, layer, t)
            out += sig
        return out

    def ht_root(s, M, sig, p, tree, leaf):
        size = (s.hp + s.len) * s.n
        for i, layer, t in s.places(tree, leaf):
            M = s.xmss_from(i, sig[layer * size:][:size], M, p, layer, t)
        return M

    def fors(s, sk, p, A):
        secret = [s.tweak(p, A[:16] + be(6, 4) + A[20:24] + be(i, 8), sk) for i in range(s.k << s.a)]
        return secret, s.levels([s.tweak(p, A[:24] + be(i, 8), x) for i, x in enumerate(secret)], s.a, p, A[:24])

    def leaves(s, md):
        return [(i << s.a) + x for i, x in enumerate(digits(md, s.a, s.k))]

    def fors_sign(s, md, sk, p, A):
        secret, nodes = s.fors(sk, p, A)
        return b"".join(secret[i] + b"".join(nodes[z][i >> z ^ 1] for z in range(s.a)) for i in s.leaves(md))

    def fors_from(s, sig, md, p, A):
        x = s.parts(sig)
        roots = [s.climb(s.tweak(p, A[:24] + be(i, 8), x[j * (s.a + 1)]), i, x[j * (s.a + 1) + 1:][:s.a], p, A[:24])
                 for j, i in enumerate(s.leaves(md))]
        return s.tweak(p, A[:16] + be(4, 4) + A[20:24] + bytes(8), b"".join(roots), True)

    def split(s, digest):
        a, b, _ = s.cut
        return digest[:a], num(digest[a:a + b]) % 2**(s.h - s.hp), num(digest[a + b:]) % 2**s.hp

    def keygen(s, sk, prf, p):
        pk = p + s.xmss(sk, p, s.d - 1, 0)[-1][0]
        return sk + prf + pk, pk

    def sign(s, M, key, r):
        sk, prf, p, root = s.parts(key)
        R = s.prf_msg(prf, r or p, M)
        md, tree, leaf = s.split(s.h_msg(R, p, root, M))
        A = address(0, tree, 3, leaf, 0, 0)
        sig = s.fors_sign(md, sk, p, A)
        return R + sig + s.ht_sign(s.fors_from(sig, md, p, A), sk, p, tree, leaf)

    def verify(s, M, sig, pk):
        """On small trees a changed R can select the same leaves, so a changed signature is not assumed to fail."""
        n, end = s.n, (1 + s.k * (s.a + 1)) * s.n
        if len(sig) != end + (s.h + s.d * s.len) * n:
            return False
        md, tree, leaf = s.split(s.h_msg(sig[:n], pk[:n], pk[n:], M))
        root = s.fors_from(sig[n:end], md, pk[:n], address(0, tree, 3, leaf, 0, 0))
        return s.ht_root(root, sig[end:], pk[:n], tree, leaf) == pk[n:]

def flip(X):
    i = rng.randrange(8 * len(X))
    return be(num(X) ^ 1 << i, len(X))

def scheme(s):
    n, r = s.n, rng.randbytes
    sk, prf, p, M, A = r(n), r(n), r(n), r(n), r(32)
    layer, tree, pair = rng.randrange(256), rng.getrandbits(96), rng.getrandbits(32)
    W, X, leaf, top = address(layer, tree, 0, pair, 7, 7), address(layer, tree, 9, 7, 7, 7), rng.randrange(2**s.hp), s.h - s.hp
    s.line("values", [], n, s.h, s.d, s.hp, s.a, s.k, s.lg, s.m, s.w, s.len1, s.len2, s.len, 2**s.a)
    text, l = r(rng.randrange(200)), rng.randrange(9)
    s.line("msg", [sk, prf, p, text], s.prf_msg(sk, prf, text), s.h_msg(sk, prf, p, text))
    s.line("PRF", [p, A, sk, M], s.tweak(p, A, sk), s.tweak(p, A, sk), s.tweak(p, A, sk + M, True))
    s.line("T", [l, p, A, M * l], s.tweak(p, A, M * l, True))
    for i in range(min(s.w, 3)):
        for steps in {0, 1, s.w - 1 - i, s.w - i}:
            s.line("chain", [M, i, steps, p, A], s.chain(M, i, steps, p, A) if i + steps < s.w else None)
    for m in M, bytes(n), b"\xff" * n:
        s.line("wots_msg", [m], *s.msg(m))
    sig = s.wots(s.msg(M), sk, p, layer, tree, pair)
    s.line("wots_pkGen", [sk, p, W], s.wots_from(sig, M, p, layer, tree, pair))
    s.line("wots_sign", [M, sk, p, W], sig)
    sig = r(s.len * n)
    s.line("wots_pkFromSig", [sig, M, p, W], s.wots_from(sig, M, p, layer, tree, pair))
    nodes = s.xmss(sk, p, layer, tree)
    for z in range(s.hp + 2):
        i = rng.randrange(len(nodes[z])) if z <= s.hp else 0
        s.line("xmss_node", [sk, i, z, p, X], nodes[z][i] if z <= s.hp else None)
        s.line("xmss_node", [sk, 2**s.hp >> z or 1, z, p, X], None)
    s.line("xmss_sign", [M, sk, leaf, p, X], s.xmss_sign(M, sk, leaf, p, layer, tree)[0])
    sig = r((s.len + s.hp) * n)
    s.line("xmss_pkFromSig", [leaf, sig, M, p, X], s.xmss_from(leaf, sig, M, p, layer, tree))
    tree = rng.getrandbits(top) if top else 0
    sig = s.ht_sign(M, sk, p, tree, leaf)
    key, pk = s.keygen(sk, prf, p)
    s.line("ht_sign", [M, sk, p, tree, leaf], sig)
    s.line("ht_verify", [M, sig, p, tree, leaf, pk[n:]], True)
    s.line("ht_verify", [M, flip(sig), p, tree, leaf, pk[n:]], False)
    secret, nodes = s.fors(sk, p, A)
    for z in range(s.a + 2):
        i = rng.randrange(len(nodes[z])) if z <= s.a else 0
        s.line("fors_node", [sk, i, z, p, A], nodes[z][i] if z <= s.a else None)
        s.line("fors_node", [sk, s.k << s.a >> z, z, p, A], None)
    s.line("fors_skGen", [sk, p, A, len(secret) - 1], secret[-1])
    md, sig = r(s.cut[0]), r(s.k * (s.a + 1) * n)
    s.line("fors_sign", [md, sk, p, A], s.fors_sign(md, sk, p, A))
    s.line("fors_pkFromSig", [sig, md, p, A], s.fors_from(sig, md, p, A))
    digest = r(s.m)
    s.line("split", [digest], *s.split(digest))
    s.line("slh_keygen_internal", [sk, prf, p], key, pk)
    s.line("slh_keygen", [sk, prf, p], key, pk)
    for i in range(3):
        s.line("slh_keygen", [None if i == j else v for j, v in enumerate((sk, prf, p))], None)
    for op, v in ("PublicKeyCheck", pk), ("PrivateKeyCheck", key):
        for bad in v[:-1], v + b"\0":
            s.line(op, [bad], None)
        s.line(op, [v], v)
    for i, fails in enumerate((True, False, True, True)):
        bad = key[:i * n] + flip(key[i * n:][:n]) + key[(i + 1) * n:]
        s.line("PrivateKeyCheck", [bad], None if fails else bad)
    arc = rng.choice([*PH, 11, 12])
    for rand, ctx in (b"", b""), (M, r(rng.randrange(256))), (b"", r(255)), (M, r(256)):
        for op, more, body in ("slh_", [ctx], b"\0"), ("hash_slh_", [ctx, arc], b"\1"):
            body += be(len(ctx), 1) + ctx + (text if op == "slh_" else b"".join(switch(arc, text)))
            sig = s.sign(body, key, rand)
            s.line(op + "sign", [text, *more, key, rand], sig if len(ctx) < 256 else None)
            s.line(op + "sign", [text, *more, key, None], None)
            s.line(op + "verify", [text, sig, *more, pk], len(ctx) < 256)
            sig = flip(sig)
            s.line(op + "verify", [text, sig, *more, pk], len(ctx) < 256 and s.verify(body, sig, pk))
    for rand in b"", M:
        sig = s.sign(text, key, rand)
        s.line("slh_sign_internal", [text, key, rand], sig)
        for v in sig, sig[:-1], sig + b"\0", flip(sig), b"":
            s.line("slh_verify_internal", [text, v, pk], s.verify(text, v, pk))

line("types", [], *range(7))
for arc, limit in (1, 2**61), (3, 2**125), (2, 2**125), (4, 2**61):
    line("takes", [arc, limit - 1], True); line("takes", [arc, limit], False)
line("takes", [11, 2**200], True); line("takes", [12, 2**200], True)
for n, limit in (16, 2**61 - 80), (24, 2**125 - 152), (32, 2**125 - 160):
    for l in limit - 1, limit:
        Set("SHA2", n, 2, 1, 1, 1, 4).line("fits", [l], l < limit)
        Set("SHAKE", n, 2, 1, 1, 1, 4).line("fits", [l], True)
for l in 2**32, 2**32 + 1:
    Set("SHAKE", 16, 2, 1, 1, 1, 4).line("T-takes", [l], l <= 2**32)
for l in 2**37, 2**37 + 1, 2**38, 2**38 + 1:
    line("MGF1-takes", [l], l <= 2**37, l <= 2**38)
edge = (24, 128, 4, 30, 4, 32), (16, 96, 96, 0, 2**32, 1), (32, 0, 2**32, 32, 1, 8), (16, 97, 97, 1, 1, 64), \
    (16, 98, 98, 1, 1, 4), (16, 33, 1, 1, 1, 4), (24, 0, 0, 1, 1, 48), (24, 0, 1, 1, 1, 48), \
    (16, 0, 256, 1, 1, 4), (32, 0, 256, 1, 1, 4), (16, 65, 65, 1, 1, 4), (24, 66, 66, 1, 1, 4), (32, 96, 3, 1, 1, 4)
for values in edge:
    for i in range(6):
        for e in -1, 0, 1:
            v = [x + e * (i == j) for j, x in enumerate(values)]
            if min(v) >= 0:
                line("SHAKE.fits", v + [0], valid(*v))
                line("SHA2.fits", v + [0], valid(*v) and v[2] <= 256 and v[1] - v[1] // v[2] <= 64)
for n in range(70):
    for lg in range(12):
        line("gen_len2", [n, lg], lg and next(i for i in range(1, 99) if 2**(lg * i) > up(8 * n, lg) * (2**lg - 1)) or None)
for count in range(int(sys.argv[2])):
    s, A, x = rng.randbytes(rng.randrange(40)), rng.randbytes(32), rng.getrandbits(rng.choice([8, 32, 64, 96, 120]))
    i, b = rng.randrange(len(s) + 2), rng.randrange(20)
    line("Trunc", [i, s], s[:i] if i <= len(s) else None)
    line("strings", [i, 3, (s * 9 + bytes(123))[:3 * i]], *((s * 9 + bytes(123))[3 * c:3 * c + 3] for c in range(i)))
    line("toInt", [s], num(s)); line("toByte", [x, i], be(x, i))
    for l in {0, i, 8 * len(s) // (b or 1), 8 * len(s) // (b or 1) + 1}:
        line("base_2b", [s, b, l], *(digits(s, b, l) if l * b <= 8 * len(s) else [None]))
    put = lambda A, at, size: A[:at] + be(x, size) + A[at + size:]
    for op, A, (l, t, y) in ("Table1", A, (4, 12, 4)), ("Table3", A[:22], (1, 8, 1)):
        e = l + t + y
        line(op, [A, x], put(A, 0, l), put(A, l, t), put(A, l + t, y)[:e] + bytes(12), put(A, e, 4), put(A, e + 4, 4),
             put(A, e + 4, 4), put(A, e + 8, 4), put(A, e + 8, 4), num(A[e:e + 4]), num(A[e + 8:]))
    A, M = rng.randbytes(32), rng.randbytes(rng.randrange(300))
    line("compress", [A], short(A))
    for arc in *PH, 11, 12:
        line("switch", [arc, M], *switch(arc, M))
    line("SHAKE", [M, i * 9], hashlib.shake_128(M).digest(i * 9), hashlib.shake_256(M).digest(i * 9))
    line("MGF1", [M, i * 5], mgf1("sha256", M, i * 5), mgf1("sha512", M, i * 5))
    line("HMAC", [M, s], hmac.digest(M, s, "sha256"), hmac.digest(M, s, "sha512"))
    if count % 3 == 0:
        c = count // 3
        n, d, hp = (16, 24, 32)[c % 3], 3 - c // 2 % 3, (2, 1, 3, 0)[c % 4]
        lg = (1, 3, 2, 2, 3, 4, 4, 6)[c % 8]
        scheme(Set(("SHA2", "SHAKE")[c // 3 % 2], n, d * hp, d, rng.randrange(5), rng.randrange(1, 6), lg if 8 * n % lg == 0 else 2))
