"""Attacks on a variant of d-hash's lottery with no cap and no windows, and with signing keys numbered by wins (SHA-256, fixed seeds). It imports nothing from that folder."""
import hashlib, math, random
import numpy as np
from scipy.stats import binom
R = random.Random(1); N = 2**20
def H(*a): return hashlib.sha256(b"".join(x if isinstance(x, bytes) else x.to_bytes(4, "big") for x in a)).digest()
def chain(L):
    rho = R.randbytes(16); x = [R.randbytes(32)]
    for j in range(L, 0, -1): x.append(H(b"c", rho, j, x[-1]))
    return rho, x[::-1]
def logs(pk, beta, x): return np.array([math.log((int.from_bytes(H(b"g", pk, beta, j, x[j])[:8], "big")+1)/2**64) for j in range(1, len(x))])
def wins(lu, p): return np.cumsum(1+np.floor(lu/math.log1p(-p))).astype(int)
def ticket_ok(pk, beta, p, slot, j, v):
    x = [v]
    for i in range(j, 0, -1): x.append(H(b"c", pk[:16], i, x[-1]))
    return x[-1] == pk[16:48] and wins(logs(pk, beta, x[::-1]), p)[-1] == slot

# One-time signature: D chains of 256 narrow values, fixed digit sum, the ticket's secret as randomiser.
def digits(pk, j, r, m, c, D): return H(b"d", pk, j, r, m, c)[:D]
def first(pk, j, r, m, D): return next(c for c in range(2**16) if sum(digits(pk, j, r, m, c, D)) == 255*D//2)
def climb(rho, j, i, v, a, b):
    for s in range(a, b): v = hashlib.sha256(b"w"+rho+bytes((j >> 8, j & 255, i, s))+v).digest()[:16]
    return v
def keygen(L, D):
    rho, x = chain(L); sk = {j: [R.randbytes(16) for _ in range(D)] for j in range(1, L+1)}
    h = math.ceil(math.log2(L))
    T = [[H(b"l", rho, j, *[climb(rho, j, i, sk[j][i], 0, 255) for i in range(D)])[:16] if j <= L else bytes(16) for j in range(1, 2**h+1)]]
    for l in range(h): T.append([H(b"n", rho, l, i, T[l][2*i], T[l][2*i+1])[:16] for i in range(len(T[l])//2)])
    return rho+x[0]+T[h][0], x, sk, T
def sign(pk, x, sk, T, j, m, D):
    c = first(pk, j, x[j], m, D); d = digits(pk, j, x[j], m, c, D)
    return (j.to_bytes(2, "big")+x[j]+c.to_bytes(2, "big")+b"".join(climb(pk[:16], j, i, sk[j][i], 0, d[i]) for i in range(D))
            + b"".join(T[l][((j-1) >> l) ^ 1] for l in range(len(T)-1)))
def verify(pk, beta, p, slot, m, s, D):
    rho = pk[:16]; j = int.from_bytes(s[:2], "big"); r = s[2:34]; d = digits(pk, j, r, m, int.from_bytes(s[34:36], "big"), D)
    v = [s[i:i+16] for i in range(36, len(s), 16)]
    n = H(b"l", rho, j, *[climb(rho, j, i, v[i], d[i], 255) for i in range(D)])[:16]; a = j-1
    for l, w in enumerate(v[D:]): n = H(b"n", rho, l, a >> 1, *((w, n) if a & 1 else (n, w)))[:16]; a >>= 1
    return sum(d) == 255*D//2 and n == pk[48:] and bool(ticket_ok(pk, beta, p, slot, j, r))
msg = lambda beta, slot, text: H(b"m", beta, int(slot), text)      # generously, the slot and beacon are signed too

print("1. Forward security, full size")
p = 1e-3; pk, x, sk, T = keygen(1206, 16); beta = R.randbytes(32); w = wins(logs(pk, beta, x), p)
m = msg(beta, w[0], b"honest"); s = sign(pk, x, sk, T, 1, m, 16); print("   honest:", len(s), "B, key", len(pk), "B, accepted", verify(pk, beta, p, w[0], m, s, 16))
theft = N//2; spent = int((w <= theft).sum())
for j in range(1, spent+1): del sk[j]
back = [(int(theft - wins(logs(pk, b, x[:spent+2]), p)[spent]), b) for b in (R.randbytes(32) for _ in range(1000))]
d, b = max(back); m = msg(b, theft-d, b"forged")
print(f"   theft at {theft} with {spent} keys erased: {sum(t > 0 for t, _ in back)} of 1000 other beacons allow a past slot; best is {d} slots back; accepted",
      verify(pk, b, p, theft-d, m, sign(pk, x, sk, T, spent+1, m, 16), 16))
t = wins(logs(pk, beta, x), 2*p)[spent]; m = msg(beta, t, b"forged")
print(f"   same beacon, doubled stake: signs for slot {t}; accepted", verify(pk, beta, 2*p, t, m, sign(pk, x, sk, T, spent+1, m, 16), 16))
for mean in (0.1, 1, 10, 524):
    k = np.arange(1500); f = binom.pmf(k, theft, mean/theft)
    print(f"   {mean} wins expected before the theft: share of past wins signable under one fresh beacon {(np.maximum(k[:, None]-k, 0)*np.outer(f, f)).sum()/mean:.3f}")

print("2. Randomiser known before the message, 32-bit digest")
cost = []; ok = 0
for trial in range(5):
    pk2, x2, sk2, T2 = keygen(4, 4); t = wins(logs(pk2, beta, x2), p)[0]; seen = {}; n = 0
    while True:
        m = R.randbytes(8); c = first(pk2, 1, x2[1], m, 4); n += c+1; d = digits(pk2, 1, x2[1], m, c, 4)
        if d in seen: break
        seen[d] = m
    s = sign(pk2, x2, sk2, T2, 1, seen[d], 4); ok += verify(pk2, beta, p, t, m, s[:34]+c.to_bytes(2, "big")+s[36:], 4); cost.append(n)
print(f"   {ok} of 5 forgeries accepted, mean 2^{math.log2(np.mean(cost)):.1f} hashes; predicted 2^{math.log2(math.pi/2*384*2**32)/2:.1f}; at full size 2^{math.log2(math.pi/2*748*2**128)/2:.1f}")

print("3. Lowering the stake after the beacon, to win one given slot (full size, target 2^19)")
for cut in (1e-3, 1e-2):
    ok = 0; n = 500
    for _ in range(n):
        rho, x = chain(700); pk = rho+x[0]; beta = R.randbytes(32); lu = logs(pk, beta, x); t = N//2
        j = int((wins(lu, p) <= t).sum()); lo, hi = p*(1-cut), p
        for _ in range(22):
            mid = (lo+hi)/2
            if wins(lu, mid)[j-1] >= t: lo = mid
            else: hi = mid
        ok += bool(ticket_ok(pk, beta, lo, t, j, x[j]))
    print(f"   giving up at most {cut:.1%} of the stake wins it in {ok} of {n} runs (a threshold lottery: 0.1%)")

print("4. Correlated accounts: 20% of the stake, mean committee 300, quorum 200")
xs = R.randbytes(32); thr = 300*.2/200
for name, f in (("no pk in the output hash, distinct keys that share a secret", lambda a, b: H(xs, b)), ("d-hash's table, one key in every account", lambda a, b: H(b"pk", xs, b)), ("account hashed", lambda a, b: H(a, b"pk", xs, b))):
    print(f"   {name}: quorum in", sum(all(int.from_bytes(f(a, b)[:4], "big") < thr*2**32 for a in range(200)) for b in range(5000))/5000)
