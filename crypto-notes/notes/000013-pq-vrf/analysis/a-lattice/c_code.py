"""The design's C code at full size: hostile keys against its verifier, and leak tests on its proofs. Run full.py first."""
import ctypes, os, subprocess
from full import *
O = os.path.dirname(os.path.abspath(__file__)) + '/build'; D = (str(__import__("pathlib").Path(__file__).resolve().parents[2]) + '/designs/d-lattice')
open(O + '/tables.h', 'wb').write(subprocess.check_output(['python3', '-B', D + '/tables.py']))
subprocess.check_call([*'clang -O3 -w -march=native -mprefer-vector-width=512 -fno-strict-aliasing -shared -fPIC -Wl,-Bsymbolic'.split(), '-I' + O, '-I' + D, O + '/../shim.c', '-lcrypto', '-lgmp', '-lm', '-o', O + '/shim.so'])
C = ctypes.CDLL(O + '/shim.so'); C.setup(); buf = ctypes.create_string_buffer; y = buf(32); rng = np.random.default_rng(5); TC = table(1450/230, 8)
for den, pk, pr, o in pickle.load(open(O + '/cheats.pkl', 'rb')):
    C.load(pk); print('denominator', den, 'accepted, same output as full.py: %s' % (y.raw.hex() == o) if C.check(y, pr, len(pr)) else 'refused')
claim = pr[852:]; same = n = 0
for trial in range(60):                           # each later phase of the first vector is put exactly on an edge
    c = np.zeros((1,256), int); c[0,0] = 1; z = rng.integers(-1, 2, (1,3,256)); z[0,0,:4] = 190, -190, 190, -190
    t = [rng.integers(q, size=(r,256)) for q, r, _ in SH]; hs = []
    if trial % 3 == 0: c[0,:128] = rng.choice([-8,-1,0,1,8], 128); t[2:] = [0*x + rng.choice([0, P.q-1, P.q//2]) for x in t[2:]]
    def get(F): hs.append((F, int(rng.random() < .02))); return hs[-1][1]
    z2 = u = stretch(P, A6, t, c, z, hinted(get)); A = list(A6)
    for i in range(2, 7):
        if i == 6: A.append(XOF(2, enc(t[:6])).uni(P.q, 8, 36, 256))
        if trial % 3 == 0: continue
        phi = rng.choice([P.q-1] if trial % 6 == 1 else [0, 1, P.D-1, P.D, P.q//2, P.q//2+1, P.q-2, P.q-1], t[i].shape); t[i] = (phi - mul(A[i], u, P.q)[0]) % P.q
        if i < 6: r, tau = P.rad[i-2], 4**(i-2); u = sum(shift(part(f, 0, tau, r), a*tau) for a, f in enumerate((phi//P.D).reshape(r, -1, 256)))[None]
    M = 0
    for F, s in reversed([(TC, a+8) for a in c[0,:128]] + [(TZ, a+190) for a in z.ravel()] + hs): f = F[s+1]-F[s]; M = (M//f << 16) + M % f + F[s]
    if M >> 6816: continue
    K = NS(A=A, t=t, pk=enc(t)); assert C.load(K.pk); pr = le(M, 852) + claim; C.check(y, pr, len(pr)); C.last(y, len(claim))
    n += 1; same += (np.unpackbits(np.frombuffer(y.raw[:16], 'u1'), bitorder='little') == challenge(K, b'x', claim, c, z2)).all()
print('hostile keys', n, 'with the same challenge in both verifiers', same, flush=True)

K = keygen(bytes(32)); pk = buf(323328); C.fresh(pk, bytes(32)); assert pk.raw == K.pk
V = np.concatenate([K.s[0], K.e[0], K.s[1], K.e[1], K.s[2]]); XV = np.stack([shift(V, j).ravel() for j in range(128)]).astype(float); rows = []; pr = buf(1000)
for i in range(4000):
    before = C.tries(); C.make(pr, le(i, 32)); M = num(pr.raw[:852]); hs = []
    def get(F):
        global M; r = M & 65535; s = bisect.bisect_right(F, r)-1; M = (M >> 16)*(F[s+1]-F[s]) + r - F[s]; return s
    def cut(i, k, u, W): r = hinted(get)(i, k, u, W); hs.append((u//W - r).ravel()); return r
    c = np.array([[get(TC)-8 for _ in range(128)] + [0]*128]); z = np.array([get(TZ)-190 for _ in range(768)])
    stretch(P, K.A, K.t, c, z.reshape(1,3,256), cut); assert M == 0
    c = c[0,:128]; o = c & 1; a = XV[:,:768] @ z; h = XV[:,768:] @ np.concatenate(hs)
    rows.append([o*c @ a, o*c @ h, o*a @ h, (o - o.mean()) @ a**2, o @ a, C.tries() - before])
r = np.array(rows); m, se = r.mean(0), r.std(0)/len(r)**.5
for i, k in enumerate(['c against z', 'c against hints', 'z against hints', 'variance of z along moves made', 'mean of z along moves made']): print(f'  {k:32} z = {m[i]/se[i]:+.1f}')
print(f'{len(r)} proofs of one input under one key; a coin for the walk would give z = {64*512/se[0]:.0f} in the first line; attempts {m[5]:.2f} +- {se[5]:.2f}')
