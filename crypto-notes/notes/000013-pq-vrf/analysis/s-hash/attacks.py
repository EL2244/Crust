"""Attacks on d-hash. Parts 1 to 3 run against the design's ref.py, at full hash length."""
import sys, copy, os, random, math, itertools
from hashlib import sha256
import numpy as np
sys.dont_write_bytecode = True
sys.path.insert(0, (str(__import__("pathlib").Path(__file__).resolve().parents[2]) + "/designs/d-hash"))
import ref
random.seed(2); os.urandom = random.Random(2).randbytes
ok = lambda s, t, m, sig: bool(sig) and ref.signature_root(b"pk", s.rho, 1024, 8, t, m, sig, 2048) == s.tree.root
base = ref.Signer(1024, 8, 2048)

# 1. The leader is corrupted as soon as its block appears.
def sign_without_tick(s, *a):
    "ref.py's signer with its tick before release switched off."
    s.advance = lambda slot: None; sig = s.sign(*a); del s.advance; return sig
for tick in (0, 1):
    n = 0
    for t in random.sample(range(2047), 100):
        s = copy.deepcopy(base); s.advance(t); assert ok(s, t, b"block", (ref.Signer.sign if tick else sign_without_tick)(s, b"pk", t, b"block"))
        n += ok(s, t, b"other", s.sign(b"pk", t, b"other"))
    print(f"1. theft just after signing, {'with a tick' if tick else 'without a tick'} before release: second block accepted in {n} of 100 slots", flush=True)

# 2. A signer restarts from an older state, and signs in a later slot of the same run.
def chance(lo):
    p = np.ones(1)
    for a in lo: p = np.convolve(p, (np.arange(256) >= a)/256)
    return p[2040]
cases = []
for i in range(200):
    got = []
    for t in (100, 600):
        s = copy.deepcopy(base); s.advance(t); m = os.urandom(8); sig = s.sign(b"pk", t, m)
        got.append((sig, ref.digits(b"pk", 0, sig[:16], ref.U(t) + m, ref.I(sig[16:18]) // 8)))
    cases.append((-math.log2(chance(map(min, got[0][1], got[1][1]))), got))
cases.sort(); cost, got = cases[4]; low = [min((d[i], sig[18+16*i:34+16*i]) for sig, d in got) for i in range(16)]; sig = got[1][0]
for k in itertools.count():
    m = b"forged%d" % k; d = ref.digits(b"pk", 0, sig[:16], ref.U(600) + m, 0)
    if d and all(a >= b[0] for a, b in zip(d, low)): break
forged = sig[:16] + bytes(2) + b"".join(ref.run(base.rho, 0, i, low[i][1], low[i][0], d[i]) for i in range(16)) + sig[274:]
print(f"2. one key used in two slots: median forgery 2^{cases[100][0]:.1f} hashes; a cheap case (2^{cost:.1f}) took 2^{math.log2(k+1):.1f}, accepted: {ok(base, 600, m, forged)}", flush=True)

# 3. Beacons of earlier slots come from the prover, and only the slot's own is authentic.
lot = ref.Lottery(4096, 16, 1, 8); key = lot.keygen(); acct = bytes(32); real = ref.beacons()
hit = lambda pos, t, b: ref.gap(ref.I(ref.out(key.pk, pos, key.secret(pos), b"g" + acct + ref.PAD + ref.U(t) + b)), lot.cap, 1) == 0
def pick(pos, t, want): return next(b for b in iter(lambda: os.urandom(32), 0) if hit(pos, t, b) == want)
won = tried = 0
for w in range(4):
    for t in range(4096*w + 16, 4096*w + 4096):
        tried += 1; i = next((i for i in range(16) if hit(16*w + i, t, real(t))), None)
        if i is not None:
            fake = lambda e: real(e) if e == t else pick(16*w + min(e % 4096, i), e, e % 4096 < i)
            won += lot.verify(key.pk, acct, fake, t, key.prove(16*w + i)) is not None
print(f"3. forged earlier beacons: {won} accepted wins in {tried} slots, {won/tried*1000:.1f} times the rate", flush=True)

# 4. The owner chooses its window's first slot after the beacon, among 8,192.
n = 0
for _ in range(100):
    lot = ref.Lottery(ref.N, 1498, ref.N); key = lot.keygen()
    n += any(0 <= 2**19 - t < 8192 for t, _, _ in lot.candidates(key, acct, ref.beacons()))
print(f"4. start of the window chosen after the beacon: a win lands on slot 2^19 in {n} of 100 runs", flush=True)

# 5. Self-salting chain with 32-bit values: one collision, reused by every account and beacon.
F = lambda j, a, b: sha256(b"rho" + ref.U(j) + a + b).digest()[:4]
J, a, seen = 8, b"salt", {}
for k in itertools.count():
    b = ref.U(k); other = seen.setdefault(F(J, a, b), b)
    if other != b: break
def history(last):
    x = {J: last, J-1: a}
    for j in range(J, 0, -1): x[j-2] = F(j, x[j-1], x[j])
    return x
hs = history(b), history(other); pk = hs[0][-1] + hs[0][0]; assert pk == hs[1][-1] + hs[1][0]
seats = lambda j: sum(any(ref.I(ref.out(pk, j, h[j], ref.U(u) + b"beacon")) < 2**256 // 100 for h in hs) for u in range(100000))
print(f"5. one collision (2^{math.log2(k):.1f} hashes), 100,000 accounts at 1%: {seats(J-1)} seats in slot {J-1}, {seats(J)} in slot {J}", flush=True)

# 6. A 256-bit chain sent in halves: 16 B a slot, checked after every second slot.
xs = [os.urandom(32)]
for _ in range(512): xs.append(ref.step(xs[-1]))
state = xs.pop(); halves = [h for x in xs[::-1] for h in (x[:16], x[16:])]
for u, v in zip(halves[::2], halves[1::2]): assert ref.step(u + v) == state; state = u + v
print(f"6. chain in halves: {len(halves)} slots at {len(halves[0])} B")
