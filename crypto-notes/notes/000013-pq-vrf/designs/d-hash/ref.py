"""Reference for the table VRFs at 2^20 slots, on SHA-256. Run it to check correctness and byte counts.

Keys are built in full, except where a test says "filler": there the subtrees off the tested path
are random strings, because the whole key would take 2^32 hashes. Nothing here is constant-time.
"""
import os, random
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
N = 1 << 20
def H(*parts): return sha256(b"".join(parts)).digest()     # the first part is a one-byte label
def U(i, n=4): return i.to_bytes(n, "big")
def I(b): return int.from_bytes(b, "big")
def V(m): return U(len(m), 8) + m                          # the length comes first, against length extension
def cut(b, n): return [b[i:i+n] for i in range(0, len(b), n)]
def lg(n): return n.bit_length() - 1

# ---- trees: the root has address 1, and node a has children 2a and 2a + 1
def wide(a, data): return H(b"t", data)
def narrow(salt): return lambda a, data: H(b"n", salt, U(a), data)[:16]
class Tree:
    def __init__(s, leaves, f=wide, top=1):
        s.rows = [b"".join(leaves)]; s.n = n = len(leaves[0]); k = len(leaves)
        while k > 1:
            k //= 2; r = s.rows[-1]
            s.rows.append(b"".join(f(top*k + i, r[2*n*i:2*n*i+2*n]) for i in range(k)))
        s.root = s.rows[-1]
    def path(s, i): return b"".join(r[(i >> d ^ 1)*s.n:((i >> d ^ 1) + 1)*s.n] for d, r in enumerate(s.rows[:-1]))
def climb(node, a, path, f=wide):
    for sib in cut(path, len(node)):
        node = f(a >> 1, sib + node if a & 1 else node + sib); a >>= 1
    return node

# ---- the chain tree: position c*L + j is step j + 1 of chain c
def step(x, k=1):
    for _ in range(k): x = sha256(b"c" + x).digest()
    return x
def head(rho, L, pos, x): return H(b"l", rho, U(pos), x) if L == 1 else step(x, pos % L + 1)
def out(pk, pos, x, m): return H(b"y", pk, U(pos), x, V(m))
def interleaved(slot, chains, L): return slot % chains*L + slot // chains
class Table:
    def __init__(s, chains, L):
        s.C, s.L, s.seed, s.rho, s.held = chains, L, os.urandom(32), os.urandom(16*(L == 1)), (None, None)
        s.tree = Tree([head(s.rho, L, c*L + L-1, s.last(c)) for c in range(chains)]); s.pk = s.rho + s.tree.root
    def last(s, c): return H(b"s", s.seed, U(c))[:16 if s.L == 1 else 32]
    def secret(s, pos):
        c, j = divmod(pos, s.L)
        if s.held[0] != c:
            xs = [s.last(c)]
            for _ in range(s.L - 1): xs.append(step(xs[-1]))
            s.held = c, xs[::-1]
        return s.held[1][j]
    def eval(s, pos, m): return out(s.pk, pos, s.secret(pos), m)
    def prove(s, pos): return s.secret(pos) + s.tree.path(pos // s.L)
    def audit(s):
        """The registrar's work. It sees only the heads, and draws the salt after receiving them."""
        heads = cut(s.tree.rows[0], 32); salt = os.urandom(16); f = narrow(salt)
        s.tree = Tree([f(s.C + c, x) for c, x in enumerate(heads)], f); s.pk = s.rho + salt + s.tree.root
def verify(pk, chains, L, pos, m, proof, audited=False):
    k = 16 if L == 1 else 32; n = 16 if audited else 32
    if len(proof) != k + n*lg(chains) or not 0 <= pos < chains*L: return None
    x, a = proof[:k], chains + pos // L; node = head(pk[:16], L, pos, x); f = wide
    if audited: f = narrow(pk[-32:-16]); node = f(a, node)
    return out(pk, pos, x, m) if climb(node, a, proof[k:], f) == pk[-n:] else None
def follow(pk, state, pos, m, x):
    """One chain. The state is the last accepted (position, secret), and at first (-1, pk)."""
    return out(pk, pos, x, m) if len(x) == 32 and state[0] < pos < N and step(x, pos - state[0]) == state[1] else None

# ---- the self-salting chain: slots are 1..N, and the verifier holds the two values before the slot
def F(rho, j, a, b): return H(b"f", rho, U(j), a, b)[:17]
class SelfSalting:
    def __init__(s):
        rho = os.urandom(16); s.x = x = {N: os.urandom(17), N+1: os.urandom(17)}
        for j in range(N+1, 0, -1): x[j-2] = F(rho, j, x[j-1], x[j])
        s.pk = rho + x[-1] + x[0]
def follow17(pk, state, j, m, x):
    return out(pk, j, x, m) if len(x) == 17 and 1 <= j <= N and F(pk[:16], j, state[17:], x) == state[:17] else None
def jump17(pk, state, i, j, m, p):
    """After skipped slots: the follower has seen slot i, and the proof is the values of slots j - 1 and j."""
    if len(p) != 34 or not 0 <= i < j - 1 < N: return None
    y, z = p[:17], p[17:]
    for t in range(j, i, -1): y, z = F(pk[:16], t, y, z), y
    return out(pk, j, p[17:], m) if y + z == state else None
def close17(pk, state, x):
    """A retiring key shows the value beyond its last slot, which has no output."""
    return len(x) == 17 and F(pk[:16], N + 1, state[17:], x) == state[:17]

# ---- the spend-on-win lottery
PAD = bytes(18)     # so that one secret's draws share their first two blocks of SHA-256
@lru_cache(None)
def powers(cap):
    p = [int((1 - cap)*2**256)]
    for _ in range(30): p.append(p[-1]**2 >> 256)
    return p
def gap(u, cap, limit):
    """The number of losing slots before the next candidate; any result of at least limit means none."""
    g, acc, p = 0, 1 << 256, powers(cap)
    for b in range(lg(limit), -1, -1):
        if u < acc*p[b] >> 256: g += 1 << b; acc = acc*p[b] >> 256
    return g
class Lottery:
    """Windows of w slots with m secrets each, and a beacon for every e slots; e divides w."""
    def __init__(s, w, m, e, chains=1, cap=Fraction(1, 1000), slots=N):
        s.w, s.m, s.e, s.C, s.cap, s.slots, s.L = w, m, e, chains, cap, slots, slots // w*m // chains
    def keygen(s): return Table(s.C, s.L)
    def schedule(s, pk, account, beacon, slot, secrets):
        """Yields (slot, position, value) for the candidates of this slot's window, up to this slot."""
        t = slot - slot % s.w
        for pos, x in enumerate(secrets, slot // s.w*s.m):
            while t <= slot:
                epoch = t // s.e; end = (epoch + 1)*s.e; msg = account + PAD + U(epoch) + beacon(epoch)
                t = min(end, t + gap(I(out(pk, pos, x, b"g" + msg)), s.cap, s.e))
                if t < end: break
            if t > slot: return
            yield t, pos, s.cap*Fraction(I(out(pk, pos, x, b"v" + msg)), 2**256)
            t += 1
    def candidates(s, key, account, beacon):
        return [c for k in range(s.slots // s.w) for c in
                s.schedule(key.pk, account, beacon, (k+1)*s.w - 1, map(key.secret, range(k*s.m, (k+1)*s.m)))]
    def verify(s, pk, account, beacon, slot, proof):
        """Returns the slot's value. It wins if this is below its rate, which may be anything up to the cap."""
        if len(proof) != 32 + 32*lg(s.C) or not 0 <= slot < s.slots: return None
        c, j = divmod(slot // s.w*s.m, s.L); xs = [proof[:32]]
        for _ in range(j): xs.append(step(xs[-1]))
        for i in range(s.m):
            xs.append(step(xs[-1]))
            if climb(xs[-1], s.C + c, proof[32:]) == pk:
                got = list(s.schedule(pk, account, beacon, slot, xs[i::-1]))
                return got[i][2] if len(got) == i + 1 and got[i][0] == slot else None

# ---- Winternitz keys: v chains of 2^b values, whose digits sum to half of their most; chain 16 is the clock
SHORT, LONG = (16, 8, 2), (13, 10, 3)      # v, b, and the bytes that hold a clocked key's counter and number
STEPS = [U(j, 2) for j in range(1024)]
def run(rho, key, i, x, a, b):
    pre, n = rho + U(key << 5 | i), len(x); pre = (b"w" if n == 16 else b"W") + pre
    for j in STEPS[a:b]: x = sha256(pre + j + x).digest()[:n]
    return x
def digits(pk, key, r, m, ctr, c=SHORT):
    (v, b, _), x = c, I(H(b"d", pk, U(key), r, V(m), U(ctr))); d = [x >> 256 - b*(i+1) & 2**b - 1 for i in range(v)]
    return d if sum(d) == v*(2**b - 1) // 2 else None
def least(pk, key, r, m, tries, c=SHORT): return next(((k, d) for k in range(tries) if (d := digits(pk, key, r, m, k, c))), (None, None))
def values(rho, key, seed, n, d): return b"".join(run(rho, key, i, H(b"k", seed, U(i))[:n], 0, j) for i, j in enumerate(d))
def ends(rho, key, vals, d, top=255): return b"".join(run(rho, key, i, x, d[i], top) for i, x in enumerate(cut(vals, len(vals) // len(d))))
TOP = [255]*16

def one_input_prove(pk, slot, seed, m, path):
    r = H(b"r", seed)[:16]
    return r + values(pk[:16], slot, seed, 32, least(pk, slot, r, m, 1 << 17)[1]) + path
def one_input_verify(pk, slot, m, proof):
    if len(proof) != 528 + 640 or not 0 <= slot < N: return None
    r, vals = proof[:16], proof[16:528]; ctr, d = least(pk, slot, r, m, 1 << 17)
    if d and climb(H(b"o", pk[:16], U(slot), r, ends(pk[:16], slot, vals, d)), N + slot, proof[528:]) == pk[16:]:
        return H(b"Y", pk, U(slot), U(ctr), r, vals, V(m))

class Signer:
    """m one-time keys for every w slots, each with a clock. It builds the subtree for the first 'slots' slots."""
    def __init__(s, w, m, slots=N, c=SHORT):
        s.w, s.m, s.c, s.rho, s.next = w, m, c, os.urandom(16), os.urandom(32); first = s.next; leaves = []
        for k in range(slots // w):
            s.enter(k)
            leaves += [H(b"e", s.rho, U(key), values(s.rho, key, seed, 16, [2**c[1] - 1]*c[0]), run(s.rho, key, 16, clock, 0, w-1))[:16]
                       for key, seed, clock in s.keys]
        s.tree = Tree(leaves, narrow(s.rho), N // slots); s.next = first; s.enter(0)
    def enter(s, k):
        s.keys = [(k*s.m + o, H(b"K", s.next, U(o)), H(b"C", s.next, U(o))[:16]) for o in range(s.m)]
        s.next, s.now = H(b"N", s.next), k*s.w
    def advance(s, slot):
        assert slot >= s.now
        while s.now // s.w < slot // s.w: s.enter(s.now // s.w + 1)
        s.keys = [(key, seed, run(s.rho, key, 16, clock, s.now % s.w, slot % s.w)) for key, seed, clock in s.keys]; s.now = slot
    def sign(s, pk, slot, m):
        """Spends and erases a key, and ticks the other clocks before it returns. The result is valid only for slot == s.now."""
        while s.keys:
            key, seed, clock = s.keys.pop(0); ctr, d = least(pk, key, clock, U(slot) + m, 256**s.c[2] // s.m, s.c)
            if d:
                s.advance(s.now + 1)
                return clock + U(ctr*s.m + key % s.m, s.c[2]) + values(s.rho, key, seed, 16, d) + s.tree.path(key)
def signature_root(pk, rho, w, m, slot, msg, sig, slots=N, c=SHORT):
    a = 16 + c[2]; z = a + 16*c[0]
    if len(sig) != z + 16*lg(slots // w*m) or not 0 <= slot < N: return None
    clock = sig[:16]; ctr, o = divmod(I(sig[16:a]), m); key = slot // w*m + o; d = digits(pk, key, clock, U(slot) + msg, ctr, c)
    if d:
        leaf = H(b"e", rho, U(key), ends(rho, key, sig[a:z], d, 2**c[1] - 1), run(rho, key, 16, clock, slot % w, w-1))[:16]
        return climb(leaf, N // w*m + key, sig[z:], narrow(rho))
def signed_tree_verify(pk, w, m, slot, vrf_input, msg, proof):
    sub = signature_root(pk, pk[:16], w, m, slot, msg, proof[352:], 1024)
    if sub and climb(H(b"j", head(b"", 1024, slot, proof[:32]), sub), 1024 + slot // 1024, proof[32:352]) == pk[16:]:
        return out(pk, slot, proof[:32], vrf_input)

# ---- the secret walk: k tables of t secrets
@lru_cache(2)
def prefix(pk): return sha256(b"i" + pk)
def walk_index(pk, j, m, met, t): h = prefix(pk).copy(); h.update(U(j) + V(m) + met); return I(h.digest()) % t
class Walk:
    """The key hashes the roots of the tables, or if flat it lists all their leaves."""
    def __init__(s, k, t, flat=False, seed=None, rho=None):
        s.k, s.t, s.flat, s.seed, rho = k, t, flat, seed or os.urandom(32), rho or os.urandom(16)
        leaves = ([head(rho, 1, p, s.secret(p)) for p in range(j*t, j*t + t)] for j in range(k))
        if flat: s.pk = rho + b"".join(map(b"".join, leaves))
        else: s.trees = list(map(Tree, leaves)); s.pk = rho + H(b"R", *(x.root for x in s.trees))
    def secret(s, p): return H(b"s", s.seed, U(p))[:16]
    def prove(s, m):
        met = proof = b""
        for j in range(s.k):
            i = walk_index(s.pk, j, m, met, s.t); x = s.secret(j*s.t + i); met += x; proof += x if s.flat else x + s.trees[j].path(i)
        return H(b"Z", s.pk, met, V(m)), proof
def walk_verify(pk, k, t, m, proof, flat=False):
    if len(proof) != k*(16 if flat else 16 + 32*lg(t)): return None
    met = roots = b""
    for j, part in enumerate(cut(proof, len(proof) // k)):
        i = walk_index(pk, j, m, met, t); met += part[:16]; leaf = head(pk[:16], 1, j*t + i, part[:16])
        if not flat: roots += climb(leaf, t + i, part[16:])
        elif leaf != pk[16 + 32*(j*t + i):48 + 32*(j*t + i)]: return None
    return H(b"Z", pk, met, V(m)) if flat or H(b"R", roots) == pk[16:] else None

def report(name, pk, proof, check, size):
    """The proof must verify, and must fail with a bit flipped in any one byte or with another length."""
    assert len(proof) == size and check(proof)
    for i in range(size): assert not check(proof[:i] + bytes([proof[i] ^ 1 << random.randrange(8)]) + proof[i+1:]), (name, i)
    assert not check(proof[:-1]) and not check(proof + b"0")
    print(f"{name}: proof {size} B, key {len(pk)} B", flush=True)
def beacons():
    seed = os.urandom(32)
    return lambda e: H(b"b", seed, U(e))

def main():
    random.seed(1); os.urandom = random.Random(2).randbytes      # seeded, so that ref.out can be compared
    m, acct = b"message", os.urandom(32)
    for name, L, sizes in (("Merkle table", 1, (656, 336)), ("chain tree", 1024, (352, 192))):
        key = Table(N // L, L)
        for audited in (0, 1):
            if audited: key.audit()
            for slot in [0, N-1] + random.sample(range(N), 200):
                pos = interleaved(slot, key.C, L)
                assert verify(key.pk, key.C, L, pos, m, key.prove(pos), audited) == key.eval(pos, m)
                assert not verify(key.pk, key.C, L, pos ^ 1, m, key.prove(pos), audited)
            report("audited "*audited + name, key.pk, key.prove(pos), lambda p: verify(key.pk, key.C, L, pos, m, p, audited), sizes[audited])
    key = Table(1, N); state = -1, key.pk
    for pos in sorted(random.sample(range(N-1), 1000)):
        assert follow(key.pk, state, pos, m, key.prove(pos)) == key.eval(pos, m); state = pos, key.prove(pos)
    report("chain", key.pk, key.prove(N-1), lambda p: follow(key.pk, state, N-1, m, p), 32)
    key = SelfSalting(); state = key.pk[16:]
    for j in range(1, N): assert follow17(key.pk, state, j, m, key.x[j]); state = state[17:] + key.x[j]
    report("self-salting chain, all slots", key.pk, key.x[N], lambda p: follow17(key.pk, state, N, m, p), 17)
    two = lambda j: key.x[j-1] + key.x[j]; seen = [0, 2] + sorted(random.sample(range(4, N, 2), 1000)) + [N]
    for i, j in zip(seen, seen[1:]): assert jump17(key.pk, two(i), i, j, m, two(j)) == follow17(key.pk, two(j-1), j, m, key.x[j]) and not jump17(key.pk, two(i), i, j-1, m, two(j))
    report("self-salting chain, after skipped slots", key.pk, two(N), lambda p: jump17(key.pk, two(N-1000), N-1000, N, m, p), 34)
    report("self-salting chain, closing value", key.pk, key.x[N+1], lambda p: close17(key.pk, two(N), p), 17)
    for name, lot, size in (("a beacon in each slot, 8 chains", Lottery(4096, 16, 1, 8), 128), ("a beacon in each slot, 1 chain", Lottery(8192, 24, 1), 32),
                            ("64 beacons", Lottery(N, 1498, N // 64), 32), ("one beacon", Lottery(N, 1498, N), 32)):
        key, beacon = lot.keygen(), beacons(); wins = lot.candidates(key, acct, beacon)
        for slot, pos, value in wins[::20] + wins[-1:]:
            assert lot.verify(key.pk, acct, beacon, slot, key.prove(pos)) == value
            for t, p in ((slot+1, pos), (slot-1, pos), (slot, pos ^ 1)): assert lot.verify(key.pk, acct, beacon, t, key.prove(p)) is None
        report(f"lottery, {name}, {len(wins)} wins", key.pk, key.prove(pos), lambda p: lot.verify(key.pk, acct, beacon, slot, p), size)
    signer = Signer(1024, 8); pk = key.pk + signer.rho + signer.tree.root
    def signed(p): return signature_root(pk, pk[32:48], 1024, 8, slot, m, p[32:]) == pk[48:] and lot.verify(pk[:32], acct, beacon, slot, p[:32])
    for slot, pos, _ in wins:
        signer.advance(slot); proof = key.prove(pos) + signer.sign(pk, slot, m); assert signed(proof)
    report("signed lottery, all wins", pk, proof, signed, 514)
    signer, filler = Signer(1024, 8, 8192, LONG), os.urandom(112)
    pk = key.pk + signer.rho + climb(signer.tree.root, N // 8192, filler, narrow(signer.rho))
    def signed(p): return signature_root(pk, pk[32:48], 1024, 8, slot, m, p[32:], N, LONG) == pk[48:] and lot.verify(pk[:32], acct, beacon, slot, p[:32])
    for slot, pos, _ in [x for x in wins if x[0] < 8192]:
        signer.advance(slot); proof = key.prove(pos) + signer.sign(pk, slot, m) + filler; assert signed(proof)
    report("signed lottery, 13 chains of 1,024 (filler)", pk, proof, signed, 467)
    for w, keys, size in ((1024, 8, 674), (1, 1, 786)):
        signer, key, filler, slot = Signer(w, keys, 1024), Table(1, 1024), os.urandom(320), 777
        pk = signer.rho + climb(H(b"j", key.pk, signer.tree.root), 1024, filler); signer.advance(slot)
        report(f"signed chain tree, {keys} keys for {w} slots (filler)", pk, key.secret(slot) + filler + signer.sign(pk, slot, m),
               lambda p: signed_tree_verify(pk, w, keys, slot, b"input", m, p), size)
    rho, seed, filler, slot = os.urandom(16), os.urandom(32), os.urandom(640), random.randrange(N)
    pk = rho + climb(H(b"o", rho, U(slot), H(b"r", seed)[:16], values(rho, slot, seed, 32, TOP)), N + slot, filler)
    proof = one_input_prove(pk, slot, seed, m, filler); assert not one_input_verify(pk, slot, b"other", proof)
    report("one-input VRF (filler)", pk, proof, lambda p: one_input_verify(pk, slot, m, p), 1168)
    key = Walk(14, N); y, proof = key.prove(m); assert walk_verify(key.pk, 14, N, m, proof) == y and not walk_verify(key.pk, 14, N, b"other", proof)
    report("secret walk", key.pk, proof, lambda p: walk_verify(key.pk, 14, N, m, p), 9184)
    key = Walk(35, 1 << 14, True); y, proof = key.prove(m); assert walk_verify(key.pk, 35, 1 << 14, m, proof, True) == y and not walk_verify(key.pk, 35, 1 << 14, b"other", proof, True)
    report("secret walk, tables in the key", key.pk, proof, lambda p: walk_verify(key.pk, 35, 1 << 14, m, p, True), 560)
    for flat in (0, 1):      # the values that lean/ties/VrfRefine/Walk proves
        w = Walk(2, 4, flat, bytes(range(32)), bytes(range(32, 48))); y, p = w.prove(b"abc"); assert walk_verify(w.pk, 2, 4, b"abc", p, flat) == y
        print(f"small walk, {('tree', 'flat')[flat]}: digest of the key {H(w.pk).hex()}, of the proof {H(p).hex()}, output {y.hex()}")
if __name__ == "__main__": main()
