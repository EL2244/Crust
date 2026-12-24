"""Attacks on the category 1 set, and an exact check of the walk."""
import subprocess, itertools, random
from indep import *
O = "build"; rng = np.random.default_rng(1); random.seed(1)

# 1. Lemma 5 by enumeration: three moves that are far from orthogonal, on random cosets, with the moves as long as is allowed.
mu, worst = 1 + 2.**-7, 0; n = np.arange(1, 25); sg = (-1.)**(n+1); N = 1/1.19027**2
for _ in range(20):
    B = rng.normal(size=(3, 9)); B /= np.linalg.norm(B, axis=1)[:, None]; G = N*B @ B.T; P = np.stack(np.meshgrid(*[np.arange(-24, 26)]*3, indexing="ij"), -1); Y = P + 2*rng.random(3)
    I = Y @ G; rho = np.exp(-(I*Y).sum(-1)/2); law = rho*(P % 2 == 0).all(-1)
    for j in range(3):
        i = I[..., j]; g = lambda n, a: np.exp(-(n*n*N + 2*n*a[..., None])/2) @ sg; away = g(n, abs(i)); back = np.where((-N <= i) & (i < N), g(-n, np.minimum(abs(i), N)), 1 - away)
        assert away.min() >= 0 and back.min() >= 0 and (away + back).max() <= mu
        law = (np.roll(law*np.where(i >= 0, away, back), 1, j) + np.roll(law*np.where(i >= 0, back, away), -1, j))/mu
    worst = max(worst, abs(law - rho*(P % 2 == 1).all(-1)/mu**3).sum()/law.sum())
print(f"walk: distance from the key-free law at most {worst:.1e}", flush=True); assert worst < 1e-14

# 2. A stranger flips one hint and recodes the body, so that it still parses. Theorem 5 rules out its acceptance under module-LWE.
v = VRF(SETS["1"]); pk = v.keygen(b"attack".ljust(32)); tried = won = 0
def recode(c, z, choose):
    syms = [(v.Fc, t + 8) for t in c[:128].tolist()] + [(v.Fz, t + v.Z) for t in z.ravel().tolist()]; call = itertools.count()
    def cut(u, W, i):
        k, way = v.near(u, W, i); h = choose(next(call), k)*(k < 32); syms.extend(([0, 65536 - F1[a], 65536], b) for a, b in zip(k[k < 32].tolist(), h[k < 32].tolist())); return u//W + way*h
    v.stretch(c, z, cut); return v.code(syms)
for t in range(5):
    x = bytes([t]); pr = v.prove(x, bytes(32)); a = [s for _, s in v.syms]; c = np.array([s - 8 for s in a[:128]] + [0]*128); z = np.array(a[128:896]).reshape(3, 256) - v.Z; it = iter(a[896:]); H, K = [], []
    def keep(n, k): h = 0*k; h[k < 32] = [next(it) for _ in range((k < 32).sum())]; H.append(h); K.append(k); return h
    assert recode(c, z, keep) == pr[:852]
    for call in list(range(12))*3 + [11]*8:
        F = [h.copy() for h in H]; F[call].flat[rng.choice(np.flatnonzero(K[call] < 12))] ^= 1; body = recode(c, z, lambda n, k: F[n]*(k == K[n]))
        if body: assert v.decode(body)[2] == 0; tried += 1; won += v.verify(x, body + pr[852:]) is not None
print(f"recoded hints: {won} of {tried} accepted", flush=True); assert won == 0

# 3. The C verifier reduces lazily, within stated ranges. Its first message must be exact for hostile keys and responses too.
open(O + "/d.c", "w").write('''#include "../../../designs/d-lattice/vrf.c"
#include <stdio.h>
int main(){static u8 pk[PK],pr[999],y[32];Key k;u8 n;setup();while(fread(pk,PK,1,stdin)){n=getchar();fread(pr,852+n,1,stdin);parse(&k,pk);memset(message,0,sizeof message);verify(y,&k,y,0,pr,852+n);fwrite(message,2+n+CELLS+12800,1,stdout);forget(&k);}}''')
subprocess.run(f"clang -w -O3 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -I{O} {O}/d.c -o {O}/d -lcrypto -lgmp -lm", shell=True, check=True)
def hostile(i, kind):
    q = v.qs[i]; n = (v.R[i], 256); one = np.eye(1, 256, dtype=np.int64)
    return [np.zeros(n, np.int64), np.full(n, q-1), np.full(n, q//2), (q//2 + rng.integers(0, 2, n))*one, rng.choice([0, 1, q-1, q//2, q//2+1, (v.D-1) % q, v.D % q], n), rng.integers(0, q, n)][kind]
send, want = b"", []; v.input(b"")
while len(want) < 100:
    lead = random.randrange(7); key = b"".join(pack(hostile(i, 0 if i < lead else random.randrange(6)), (v.qs[i]-1).bit_length()) for i in range(7)); v.load(key)
    c = np.zeros(256, np.int64); c[:128] = random.choice([rng.integers(-3, 4, 128), np.ones(128), rng.choice([-8, 0, 0, 8], 128), np.arange(128) == 0]); z = rng.choice([0]*40 + [-190, 190], (3, 256))
    body = recode(c, z, lambda n, k: 0*k); claim = random.randbytes(random.choice([33, 34, 60, 99]))
    if not body or not v.centres(claim)[2]: continue
    z2 = v.decode(body)[1]
    if len(want) % 2:                               # aim layer 3 exactly at cell boundaries and at the ends of the range
        c[:] = 0; c[0] = 1; body = recode(c, z, lambda n, k: 0*k)
        if not body: continue
        z2 = v.decode(body)[1]; t3 = (hostile(2, random.choice([0, 1, 2, 4])) - v.mul(v.A[2], z2[None], 2)[0]) % v.q; key = key[:34560] + pack(t3, 48) + key[34560+55296:]; v.load(key)
    v.input(b""); want.append(v.expand(c, z2, claim)[0]); send += key + bytes([len(claim)]) + body + claim
got = subprocess.run(O + "/d", input=send, capture_output=True).stdout; at = np.cumsum([0] + [len(w) for w in want])
exact = sum(got[a:a+len(w)] == w for a, w in zip(at, want)); print("hostile keys: the C verifier's first message is exact in", exact, "of", len(want), flush=True); assert exact == len(want)

# 4. The zero key answers every challenge in its binding cells. Only torsion claims would pass the value cells, and none may be clear.
bad = total = 0
for nb in 33, 34, 50, 99:
    for d in range(1, 16, 2):
        for a in range(d):
            for off in -v.G//d + 1, 0, v.G//d - 1: total += 1; bad += v.centres(bigpack([(a*4**nb//d + off) % 4**nb]*4, 2*nb))[2]
print(f"zero key: {bad} of {total} claims that two parities could pass are clear"); assert bad == 0
