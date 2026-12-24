#!/usr/bin/env python3
"""Rfc8391Second.py SEED COUNT: vectors on random inputs from XMSS as a recursion on trees, over Python's hashlib.
Rfc8391Second.py candidates: signatures for every parameter set, made from a path alone, for Xmss.java to judge."""
import hashlib, math, random, sys  # random is the Mersenne Twister

x = lambda s: "x" + s.hex()
be = lambda v, k: v.to_bytes(k, "big")
xor = lambda a, b: bytes(c ^ d for c, d in zip(a, b))
cat = b"".join
HASH = {1: lambda m: hashlib.sha256(m).digest(), 2: lambda m: hashlib.sha512(m).digest(),
        3: lambda m: hashlib.shake_128(m).digest(32), 4: lambda m: hashlib.shake_256(m).digest(64)}

class Suite:
    def __init__(s, f, n, w):
        s.f, s.n, s.w, s.lg, s.name = f, n, w, w.bit_length() - 1, f"{f} {n} {w}"
        s.l1 = math.ceil(8 * n / s.lg)
        s.l2 = math.floor(math.log2(s.l1 * (w - 1)) / s.lg) + 1
        s.len = s.l1 + s.l2
    def keyed(s, i, k, m):
        return HASH[s.f](be(i, s.n) + k + m) if s.f else hashlib.sha256(bytes([i]) + k + m).digest()[:s.n]
    def prf(s, k, m): return s.keyed(3, k, m)
    def cut(s, b): return [b[i:i + s.n] for i in range(0, len(b), s.n)]
    # a is the fixed beginning of the address: 24 bytes for chain, 20 for a key and 12 for a tree.
    def chain(s, v, i, steps, seed, a):
        for j in range(i, i + steps):
            v = s.keyed(0, s.prf(seed, a + be(j, 4) + be(0, 4)), xor(v, s.prf(seed, a + be(j, 4) + be(1, 4))))
        return v
    def digits(s, m):
        split = lambda v, k: [v // s.w**j % s.w for j in reversed(range(k))]
        d = split(int.from_bytes(m, "big"), s.l1)
        c = sum(s.w - 1 - e for e in d)
        return c, d + split(c, s.l2)
    def pk(s, sk, seed, a): return [s.chain(v, 0, s.w - 1, seed, a + be(i, 4)) for i, v in enumerate(sk)]
    def sign(s, sk, m, seed, a):
        return [s.chain(v, 0, e, seed, a + be(i, 4)) for i, (v, e) in enumerate(zip(sk, s.digits(m)[1]))]
    def from_sig(s, m, sig, a, seed):
        return [s.chain(v, e, s.w - 1 - e, seed, a + be(i, 4)) for i, (v, e) in enumerate(zip(sig, s.digits(m)[1]))]
    def rand_hash(s, l, r, seed, a):
        k, p, q = (s.prf(seed, a + be(i, 4)) for i in range(3))
        return s.keyed(1, k, xor(l, p) + xor(r, q))
    def ltree(s, pk, seed, a, height=0):
        if len(pk) == 1: return pk[0]
        up = [s.rand_hash(pk[2 * i], pk[2 * i + 1], seed, a + be(height, 4) + be(i, 4)) for i in range(len(pk) // 2)]
        return s.ltree(up + pk[2 * len(up):], seed, a, height + 1)
    def expand(s, seed): return [s.prf(seed, be(i, 32)) for i in range(s.len)]
    def sk(s, S, layer, tree, i): return s.expand(s.prf(S, be(layer, 4) + be(tree, 8) + be(0, 4) + be(i, 4) + bytes(12)))
    def node(s, key, seed, a, height, i):
        if height == 0:
            return s.ltree(s.pk(key(i), seed, a + be(0, 4) + be(i, 4)), seed, a + be(1, 4) + be(i, 4))
        l, r = (s.node(key, seed, a, height - 1, 2 * i + b) for b in (0, 1))
        return s.rand_hash(l, r, seed, a + be(2, 4) + be(0, 4) + be(height - 1, 4) + be(i, 4))
    def tree_sig(s, key, m, seed, a, h, i):
        return s.sign(key(i), m, seed, a + be(0, 4) + be(i, 4)) + [s.node(key, seed, a, j, i >> j ^ 1) for j in range(h)]
    def root(s, i, sig, m, seed, a):
        v = s.ltree(s.from_sig(m, sig[:s.len], a + be(0, 4) + be(i, 4), seed), seed, a + be(1, 4) + be(i, 4))
        for k, u in enumerate(sig[s.len:]):
            pair = (u, v) if i >> k & 1 else (v, u)
            v = s.rand_hash(*pair, seed, a + be(2, 4) + be(0, 4) + be(k, 4) + be(i >> k + 1, 4))
        return v
    def digest(s, r, root, i, m): return s.keyed(2, r + root + be(i, s.n), m)
    # XMSS is the case of one layer with an index of four bytes.
    def places(s, h, d, i): return [(y, i >> (y + 1) * (h // d), i >> y * (h // d) & (1 << h // d) - 1) for y in range(d)]
    def mt_sign(s, h, d, width, m, i, S, prf, root, seed):
        r = s.prf(prf, be(i, 32))
        v, sig = s.digest(r, root, i, m), be(i, width) + r
        for y, t, leaf in s.places(h, d, i):
            key, a = lambda j: s.sk(S, y, t, j), be(y, 4) + be(t, 8)
            sig, v = sig + cat(s.tree_sig(key, v, seed, a, h // d, leaf)), s.node(key, seed, a, h // d, 0)
        return sig
    def mt_verify(s, h, d, width, sig, m, pk, single=False):
        i, (r, *rest), (root, seed) = int.from_bytes(sig[:width], "big"), s.cut(sig[width:]), s.cut(pk[4:])
        v, k = s.digest(r, root, i, m), s.len + h // d
        for y, t, leaf in [(0, 0, i)] if single else s.places(h, d, i):
            v = s.root(leaf, rest[y * k:y * k + k], v, seed, be(y, 4) + be(t, 8))
        return int(v == root)
    def from_path(s, h, d, width, m, i, rng, single=False):
        """A key and a signature whose path above the first node is random. The top WOTS+ key signs what lies below
        it, so the root is known before the message is hashed."""
        seed, r, k = rng.randbytes(s.n), rng.randbytes(s.n), s.len + h // d
        keys = [s.expand(rng.randbytes(s.n)) for _ in range(d)]
        paths = [s.cut(rng.randbytes(s.n * (h // d))) for _ in range(d)]
        where = [(be(y, 4) + be(t, 8), leaf) for y, t, leaf in ([(0, 0, i)] if single else s.places(h, d, i))]
        sign = lambda y, v: s.sign(keys[y], v, seed, where[y][0] + be(0, 4) + be(where[y][1], 4)) + paths[y]
        roots = [s.root(where[y][1], sign(y, seed), seed, seed, where[y][0]) for y in range(d)]
        below = [s.digest(r, roots[-1], i, m)] + roots
        return roots[-1] + seed, be(i, width) + r + cat(cat(sign(y, below[y])) for y in range(d))

def candidates():
    rng, real = random.Random(8391), [Suite(f, n, 16) for f, n in ((1, 32), (2, 64), (3, 32), (4, 64))]
    sets = [("XMSS", s, h, 1) for s in real for h in (10, 16, 20)]
    shapes = ((20, 2), (20, 4), (40, 2), (40, 4), (40, 8), (60, 3), (60, 6), (60, 12))
    for kind, these in ("XMSS", sets), ("XMSSMT", [("XMSSMT", s, h, d) for s in real for h, d in shapes]):
        for oid, (_, s, h, d) in enumerate(these, 1):
            m, i = rng.randbytes(rng.randrange(50)), rng.choice([rng.randrange(2**h), 2**h - 1])
            pk, sig = s.from_path(h, d, 4 if kind == "XMSS" else -(-h // 8), m, i, rng)
            print(kind, sig.hex(), m.hex() or "-", (be(oid, 4) + pk).hex())

def flip(rng, b):
    i = rng.randrange(len(b))
    return b[:i] + bytes([b[i] ^ 1 << rng.randrange(8)]) + b[i + 1:]

def vectors(rng, count):
    out = lambda op, args, res: print("second." + op, *args, "=>", *res)
    fields = dict(setLayerAddress=(0, 4), setTreeAddress=(4, 8), setOTSAddress=(16, 4), setChainAddress=(20, 4),
                  setHashAddress=(24, 4), setLTreeAddress=(16, 4), setTreeHeight=(20, 4), setTreeIndex=(24, 4),
                  setKeyAndMask=(28, 4), setType=(12, 4))
    for turn in range(count):
        a = rng.randbytes(32)
        for op, (p, k) in fields.items():
            v = rng.randrange(256**k)
            out(op, [x(a), v], [x(a[:p] + be(v, k) + (bytes(16) if op == "setType" else a[p + k:]))])
        out("getTree", [x(a)], [int.from_bytes(a[20:24], "big"), int.from_bytes(a[24:28], "big")])
        k = rng.randrange(40)
        v = rng.randrange(256**k)
        out("toByte", [v, k], [x(be(v, k))])
        w, X = rng.choice([4, 16]), rng.randbytes(rng.randrange(9))
        whole = [int.from_bytes(X, "big") // w**j % w for j in reversed(range(8 * len(X) // (w.bit_length() - 1)))]
        k = rng.randrange(len(whole) + 1)
        out("base_w", [x(X), w, k], whole[:k])
        s = Suite(*[(1, 32, 16), (2, 64, 16), (3, 32, 16), (4, 64, 16)][turn % 4])
        K, M = rng.randbytes(3 * s.n), rng.randbytes(rng.randrange(300))
        for op, i, key, m in ("F", 0, K[:s.n], K[-s.n:]), ("H", 1, K[:s.n], K[s.n:]), ("H_msg", 2, K, M), ("PRF", 3, K[:s.n], a):
            out(op, [s.name, x(key), x(m)], [x(s.keyed(i, key, m))])
        s = Suite(0, *rng.choice([(4, 4), (5, 4), (9, 16), (10, 16), (22, 4)][:4 + (turn % 8 == 0)]))
        op = lambda name, args, res: out(name, [s.name] + args, res)
        S, seed, prf, m, root = (rng.randbytes(s.n) for _ in range(5))
        m = rng.choice([m, m, bytes(s.n), b"\xff" * s.n])
        op("len", [], [s.l1, s.l2, s.len])
        i = rng.randrange(s.w + 1)
        steps = rng.choice([rng.randrange(s.w + 1), s.w - i, max(0, s.w - 1 - i)])
        op("chain", [x(m), i, steps, x(seed), x(a)],
           ["fail" if steps and i + steps > s.w - 1 else x(s.chain(m, i, steps, seed, a[:24]))])
        bad = rng.choice([0, s.len - 1, s.len])
        op("WOTS_genSK", [x(S), bad], [x(cat(s.sk(S, 0, 0, 0))) if bad == s.len else "fail"])
        sk = s.expand(S)
        pk, sig = s.pk(sk, seed, a[:20]), s.sign(sk, m, seed, a[:20])
        op("WOTS_expandSK", [x(S)], [x(cat(sk))])
        op("WOTS_genPK", [x(cat(sk)), x(seed), x(a)], [x(cat(pk))])
        op("digits", [x(m)], [s.digits(m)[0]] + s.digits(m)[1])
        op("WOTS_sign", [x(cat(sk)), x(m), x(seed), x(a)], [x(cat(sig))])
        op("WOTS_pkFromSig", [x(m), x(cat(sk)), x(a), x(seed)], [x(cat(s.from_sig(m, sk, a[:20], seed)))])
        op("WOTS_verify", [x(m), x(cat(sig)), x(cat(pk)), x(a), x(seed)], [1])
        op("WOTS_verify", [x(m), x(cat(sig)), x(flip(rng, cat(pk))), x(a), x(seed)], [0])
        op("RAND_HASH", [x(m), x(root), x(seed), x(a)], [x(s.rand_hash(m, root, seed, a[:28]))])
        op("ltree", [x(cat(pk)), x(seed), x(a)], [x(s.ltree(pk, seed, a[:20]))])
        key, t = lambda j: s.sk(S, 0, 0, j), rng.randrange(4)
        h = rng.choice([t, 5, 32])
        start = rng.randrange(2**(h - t)) * 2**t
        op("treeHash", [h, x(S), x(seed), start, t, x(a)], [x(s.node(key, seed, a[:12], t, start >> t))])
        op("treeHash", [5, x(S), x(seed), rng.randrange(1, 2**(t + 1)), t + 1, x(a)], ["fail"])
        op("getPK", [x(a[:4] + root + seed)], [x(a[:4]), x(root), x(seed)])
        h, i, M = rng.choice([0, 1, 7, 32]), rng.randrange(2**32), rng.randbytes(rng.randrange(100))
        path = rng.randbytes(s.n * (s.len + h))
        op("XMSS_rootFromSig", [h, i, x(path), x(m), x(seed), x(a)], [x(s.root(i, s.cut(path), m, seed, a[:12]))])
        ots = s.prf(S, be(i, 32))
        op("XMSS_expandSK", [32, x(S), i], [x(ots), x(cat(s.expand(ots)))])
        tx, ty, i = rng.randrange(2**256), rng.randrange(2**256), rng.randrange(8)
        inner = s.prf(s.prf(S, be(ty, 32)), be(tx, 32))
        op("XMSSMT_expandSK", [6, 2, x(S), tx, ty, i], [x(inner), x(cat(s.expand(s.prf(inner, be(i, 32)))))])
        h = rng.randrange(4)
        root, i = s.node(key, seed, bytes(12), h, 0), rng.randrange(2**h)
        pk = a[:4] + root + seed
        op("XMSS_keyGen", [h, x(a[:4]), x(S), x(prf), x(seed), 2**h, 0], [0, x(cat(key(2**h - 1))), x(prf), x(root), x(seed), x(pk)])
        for args in [x(prf), x(seed), i, s.len - 1], ["x", x(seed), 9, 0], [x(prf), "x", 9, 0]:
            op("XMSS_keyGen", [h, x(a[:4]), x(S)] + args, ["fail"])
        sig = s.mt_sign(h, 1, 4, M, i, S, prf, root, seed)
        op("XMSS_sign", [h, x(M), i, x(S), x(prf), x(root), x(seed)], [i + 1, x(sig)])
        for t, u, v in (sig, M, pk), (flip(rng, sig), M, pk), (sig, M + b"0", pk), (sig, M, flip(rng, pk)):
            op("XMSS_verify", [h, x(t), x(u), x(v)], [s.mt_verify(h, 1, 4, t, u, v, True) if len(u) < 100 else "fail"])
        h, d = rng.choice([(1, 1), (2, 1), (2, 2), (3, 3), (4, 2), (6, 3)])
        root, i = s.node(lambda j: s.sk(S, d - 1, 0, j), seed, be(d - 1, 4) + bytes(8), h // d, 0), rng.randrange(2**h)
        pk = a[:4] + root + seed
        firsts = cat(s.sk(S, y, t, j)[0] for y in range(d) for t in range(2**((d - 1 - y) * (h // d))) for j in range(2**(h // d)))
        op("XMSSMT_keyGen", [h, d, x(a[:4]), x(prf), x(seed), x(S), d, 0, 0, 0], [0, x(firsts), x(prf), x(root), x(seed), x(pk)])
        for args in [x(prf), x(seed), x(S), 0, i >> h // d, i % 2**(h // d), 1], ["x", x(seed), x(S), d, 0, 0, 0], [x(prf), "x", x(S), d, 0, 0, 0]:
            op("XMSSMT_keyGen", [h, d, x(a[:4])] + args, ["fail"])
        h, d = rng.choice([(h, d), (8, 4), (9, 9), (16, 16), (32, 16)])
        i, width = rng.randrange(2**h), -(-h // 8)
        root = s.node(lambda j: s.sk(S, d - 1, 0, j), seed, be(d - 1, 4) + bytes(8), h // d, 0)
        pk, sig = a[:4] + root + seed, s.mt_sign(h, d, width, M, i, S, prf, root, seed)
        op("XMSSMT_sign", [h, d, x(M), i, x(S), x(prf), x(root), x(seed)], [i + 1, x(sig)])
        for t, u, v in (sig, M, pk), (flip(rng, sig), M, pk), (sig, M + b"0", pk), (sig, M, flip(rng, pk)):
            op("XMSSMT_verify", [h, d, x(t), x(u), x(v)], [s.mt_verify(h, d, width, t, u, v) if len(u) < 100 else "fail"])
        # An index beyond the tree, and the largest shapes.
        key, sig = s.from_path(3, 1, 4, M, rng.randrange(8, 2**32), rng, True)
        op("XMSS_verify", [3, x(sig), x(M), x(a[:4] + key)], [1])
        h, d = rng.choice([(4, 2), (9, 3), (30, 3)] + [(72, 9), (66, 3), (64, 2)] * (s.n > 8) + [(96, 3)] * (s.n > 11))
        key, sig = s.from_path(h, d, -(-h // 8), M, rng.randrange(256**-(-h // 8)), rng)
        op("XMSSMT_verify", [h, d, x(sig), x(M), x(a[:4] + key)], [1])

if __name__ == "__main__":
    candidates() if sys.argv[1] == "candidates" else vectors(random.Random(int(sys.argv[1])), int(sys.argv[2]))
