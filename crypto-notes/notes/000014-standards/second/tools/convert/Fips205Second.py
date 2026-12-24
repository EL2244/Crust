import hashlib, hmac, json
from Fips205 import boringssl_slhdsa, botan_slhdsa

ARCS = dict(zip("SHA2-256 SHA2-384 SHA2-512 SHA2-224 SHA2-512/224 SHA2-512/256 SHA3-224 SHA3-256 SHA3-384 SHA3-512 "
                "SHAKE-128 SHAKE-256".split(), range(1, 13)))

def cases(path):
    """The operations that each test gives. A valid signature that comes with its private key is also generated,
    but only() drops that line for the -24 sets, which have one layer of 2^21 or 2^22 leaves."""
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            p, x = g["parameterSet"], lambda k: "x" + t.get(k, "").lower()
            if "skSeed" in t:
                yield f"{p}.slh_keygen_internal {x('skSeed')} {x('skPrf')} {x('pkSeed')} => {x('sk')} {x('pk')}"
                continue
            name, extra = {"none": ("slh_%s_internal", ""), "pure": ("slh_%s", f" {x('context')}"),
                           "preHash": ("hash_slh_%s", f" {x('context')} {ARCS.get(t['hashAlg'])}")}[g["preHash"]]
            valid, r = t.get("testPassed", True), "0" if g.get("deterministic") else x("additionalRandomness")
            yield f"{p}.{name % 'verify'} {x('message')} {x('signature')}{extra} {x('pk')} => {int(valid)}"
            if valid:
                yield f"{p}.{name % 'sign'} {x('message')}{extra} {x('sk')} {r} => {x('signature')}"

def only(slow):
    """The lines that take seconds, or those that take minutes."""
    kind = lambda line: "f" if "verify" in line.split()[0] else line.split(".")[0][-1]
    return lambda path: (line for line in cases(path) if kind(line) == "fs"[slow])

def parts(path):
    """What a deterministic signature with SLH-DSA-SHA2-128f implies for the algorithms under it, and refusals."""
    p, n, hp, d, a, k, length = "SLH-DSA-SHA2-128f", 16, 3, 22, 6, 33, 35
    g = next(g for g in json.load(open(path))["testGroups"] if (g["parameterSet"], g["preHash"]) == (p, "none"))
    M, sk, sig = (bytes.fromhex(g["tests"][0][f]) for f in ("message", "sk", "signature"))
    seed, prf, pub, root = (sk[i:i + n] for i in range(0, 4 * n, n))
    x = lambda *s: " ".join(str(b) if isinstance(b, int) else "x" + b.hex() for b in s)
    adrs = lambda layer, tree, *words: b"".join(
        v.to_bytes(s, "big") for v, s in zip((layer, tree, *words, 0, 0, 0, 0), (4, 12, 4, 4, 4, 4)))
    F = lambda A, m: hashlib.sha256(pub + bytes(64 - n) + A[3:4] + A[8:16] + A[19:] + m).digest()[:n]
    cut = lambda s: [s[i:i + n] for i in range(0, len(s), n)]
    def climb(node, index, path, address):
        for z, other in enumerate(path):
            node = F(address(z + 1, index >> z + 1), other + node if index >> z & 1 else node + other)
        return node
    R, fors, ht = sig[:n], sig[n:n + k * (1 + a) * n], sig[n + k * (1 + a) * n:]
    assert R == hmac.digest(prf, pub + M, "sha256")[:n]
    mgf = R + pub + hashlib.sha256(R + pub + root + M).digest()
    digest = b"".join(hashlib.sha256(mgf + bytes([0, 0, 0, c])).digest() for c in (0, 1))[:34]
    md, tree, leaf = digest[:25], int.from_bytes(digest[25:33], "big") % 2**63, digest[33] % 8
    A, roots = adrs(0, tree, 3, leaf), b""
    for i in range(k):
        index = i * 2**a + (int.from_bytes(md, "big") >> 200 - a * (i + 1)) % 2**a
        s, *path = cut(fors[i * (1 + a) * n:(i + 1) * (1 + a) * n])
        roots += climb(F(adrs(0, tree, 3, leaf, 0, index), s), index, path, lambda z, j: adrs(0, tree, 3, leaf, z, j))
        if i in (0, k - 1):
            yield f"{p}.fors_skGen {x(seed, pub, A, index)} => {x(s)}"
            yield from (f"{p}.fors_node {x(seed, index >> z ^ 1, z, pub, A)} => {x(path[z])}" for z in range(a))
            yield f"{p}.fors_node {x(seed, i, a, pub, A)} => {x(roots[-n:])}"
    node = F(adrs(0, tree, 4, leaf), roots)
    yield f"{p}.fors_sign {x(md, seed, pub, A)} => {x(fors)}"
    yield f"{p}.fors_pkFromSig {x(fors, md, pub, A)} => {x(node)}"
    yield f"{p}.ht_sign {x(node, seed, pub, tree, leaf)} => {x(ht)}"
    yield f"{p}.ht_verify {x(node, ht, pub, tree, leaf, root)} => 1"
    yield f"{p}.ht_verify {x(node, ht, pub, tree, leaf, pub)} => 0"
    for layer in range(d):
        xmss = ht[layer * (hp + length) * n:(layer + 1) * (hp + length) * n]
        wots, path = xmss[:length * n], cut(xmss[length * n:])
        digits = [int(c, 16) for c in node.hex()]
        digits += [int(c, 16) for c in f"{sum(15 - v for v in digits):03x}"]
        ends = cut(wots)
        for i, v in enumerate(digits):
            for j in range(v, 15):
                ends[i] = F(adrs(layer, tree, 0, leaf, i, j), ends[i])
        key = F(adrs(layer, tree, 1, leaf), b"".join(ends))
        top = climb(key, leaf, path, lambda z, j: adrs(layer, tree, 2, 0, z, j))
        if layer in (0, 1, d - 1):
            A, W = adrs(layer, tree), adrs(layer, tree, 0, leaf)
            yield f"{p}.chain {x(wots[:n], digits[0], 15 - digits[0], pub, W)} => {x(ends[0])}"
            yield f"{p}.wots_pkGen {x(seed, pub, W)} => {x(key)}"
            yield f"{p}.wots_sign {x(node, seed, pub, W)} => {x(wots)}"
            yield f"{p}.wots_pkFromSig {x(wots, node, pub, W)} => {x(key)}"
            yield from (f"{p}.xmss_node {x(seed, leaf >> z ^ 1, z, pub, A)} => {x(path[z])}" for z in range(hp))
            yield f"{p}.xmss_sign {x(node, seed, leaf, pub, A)} => {x(xmss)}"
            yield f"{p}.xmss_pkFromSig {x(leaf, xmss, node, pub, A)} => {x(top)}"
        node, leaf, tree = top, tree % 2**hp, tree >> hp
    assert node == root
    pk = pub + root
    yield f"{p}.slh_keygen {x(seed, prf, pub)} => {x(sk, pk)}"
    yield from (f"{p}.slh_keygen {s} => fail" for s in (f"fail {x(prf, pub)}", f"{x(seed)} fail {x(pub)}", f"{x(seed, prf)} fail"))
    yield f"{p}.checkPublicKey {x(pk)} => {x(pub, root)}"
    yield f"{p}.checkPrivateKey {x(sk)} => {x(sk)}"
    yield from (f"{p}.checkPublicKey {x(s)} => fail" for s in (pk[:-1], pk + b"\0"))
    yield from (f"{p}.checkPrivateKey {x(s)} => fail" for s in (sk[:-1], sk + b"\0", sk[:-1] + bytes([sk[-1] ^ 1])))
    # A context that is too long, and a generator that fails.
    for ctx, r in (bytes(256), "0"), (bytes(256), x(pub)), (b"", "fail"):
        yield f"{p}.slh_sign {x(M, ctx, sk)} {r} => fail"
        yield f"{p}.hash_slh_sign {x(M, ctx, 1, sk)} {r} => fail"

def long_context(path):
    """A valid pure signature gives one on the same M' for a context that is 256 bytes longer."""
    for line in cases(path):
        op, M, sig, ctx, *rest = line.split()
        if op.endswith(".slh_verify") and rest[-1] == "1" and len(M) > 513:
            yield f"{op} x{M[513:]} {sig} {ctx}{M[1:513]} {rest[0]} => 0"

def botan(path):
    """The lines for operations that both texts have."""
    lines = (line.replace("PrivateKeyCheck", "checkPrivateKey") for line in botan_slhdsa(path))
    return (line for line in lines if line.split()[0].split(".")[1] in
            ("wots_pkGen", "slh_keygen_internal", "checkPrivateKey", "slh_verify"))

FORMATS = {"botan-slhdsa-second": botan, "acvp-slhdsa-second": only(False), "acvp-slhdsa-second-slow": only(True),
           "acvp-slhdsa-second-parts": parts, "acvp-slhdsa-second-context": long_context,
           "boringssl-slhdsa-second": lambda path: boringssl_slhdsa(path, "slh_sign_internal", bytes, "0")}
