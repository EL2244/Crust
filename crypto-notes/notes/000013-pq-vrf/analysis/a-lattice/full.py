"""Category 1, byte for byte: the first test vector, then keys with a denominator."""
import json, os, sys, bisect, pickle
from fo import *
P = CAT1; Q = 2**P.lQ; le = lambda a, n: int(a).to_bytes(n, 'little'); num = lambda b: int.from_bytes(b, 'little')
class XOF:
    def __init__(s, tag, data): s.h = hashlib.shake_128(b'FanOutVRF\x01' + bytes([tag]) + data); s.b = b''; s.i = 0
    def read(s, n):
        if s.i+n > len(s.b): s.b = s.h.digest(4*(s.i+n))
        s.i += n; return s.b[s.i-n:s.i]
    def uni(s, M, *shape):
        L = (M-1).bit_length(); o = []; n = math.prod(shape)
        while len(o) < n:
            u = num(s.read((L+7)//8)) % 2**L
            if u < M: o.append(u)
        return np.array(o, dtype=np.int64 if L < 63 else object).reshape(shape)
def pack(a, L): return le(sum(int(x) << L*i for i, x in enumerate(a)), len(a)*L//8)
H = lambda pk, x, tag, data: XOF(3, pk + le(len(x), 8) + x + bytes([tag]) + data)
SH = shapes(P); A6 = [XOF(0, bytes([i+1])).uni(q, r, c, 256) for i, (q,r,c) in enumerate(SH[:6])]
enc = lambda t: b''.join(pack(f, (SH[i][0]-1).bit_length()) for i in range(len(t)) for f in t[i])
def keygen(seed, den=1, lean=False):
    X = XOF(1, seed); w = 512; s0 = []
    for i in range(768, 0, -1):
        u = num(X.read(24)); hit = (u >> 1)*i >> 191 < w; s0.append(hit*(1-2*(u & 1))); w -= hit
    s = [np.array(s0).reshape(3, 256)] + [X.uni(255, n, 256) % 3 - 1 for n in P.n[1:]]
    e = [X.uni(255, r, 256) % 3 - 1 for _, r, _ in SH]
    if lean: s = [0*x for x in s[:6]] + s[6:]; e = [0*x for x in e]     # a cheat needs no secrecy
    t = [layer(P, i, A6[i], s, e, den) for i in range(6)]; A = A6 + [XOF(2, enc(t)).uni(P.q, 8, 36, 256)]
    t.append(layer(P, 6, A[6], s, e, den)); return NS(A=A, t=t, s=s, e=e, k=s[6], pk=enc(t))
def dot(b, zs):
    out = 0; z = zs.reshape(len(zs), -1)
    for l in range(13):
        bl = (b >> 16*l & 65535).astype(np.int64); rev = np.concatenate([bl[:,:1], -bl[:,:0:-1]], 1)
        out = out + ((z @ np.stack([shift(rev, i).ravel() for i in range(P.m)], 1)).astype(object) << 16*l)
    return out % Q
def table(nu, C):
    g = np.exp(-np.arange(-C, C+1)**2/2/nu); f = 1 + np.floor((65535-2*C)*g/g.sum()).astype(int); f[C] += 65536-f.sum()
    return [0] + np.cumsum(f).tolist()
HT = [[0, 65536-f, 65536] for f in (31135,27894,24729,21684,18801,16114,13648,11420,9437,7701,6205,4934,3872,2999,2291,1726,1283,941,680,485,341,236,161,108,72,47,30,19,12,7,5,3)]
TZ = table(1450, 190)
def hinted(get):
    def cut(i, k, u, W):
        rho = u % W; bk = np.minimum(rho, W-1-rho)//(24, 48)[i]
        h = np.array([get(HT[b]) if b < 32 else 0 for b in bk.ravel()]).reshape(u.shape)
        return u//W + np.where(rho < W//2, -h, h)
    return cut
def centres(claim):
    pl = 2*len(claim); U = Q >> pl; return np.array([(num(claim) >> pl*i) % 2**pl*U + U//2 for i in range(4)], object), U
def challenge(K, x, claim, c, z2):
    v, U = centres(claim); zs, _ = fan(P, K.A, K.t, c, z2); cells = bind(P, K.A[6], K.t[6], c, zs)//P.D
    psi = (dot(H(K.pk, x, 0, b'').uni(Q, 36, 256), zs[0]) - c[0,:128,None].astype(object)*v) % Q
    msg = le(len(claim), 2) + claim + cells.astype('<u4').reshape(-1, 1).view('u1')[:,:3].tobytes() + b''.join(le(y - y % (P.G*U), 25) for y in psi.ravel())
    return np.unpackbits(np.frombuffer(H(K.pk, x, 1, msg).read(16), 'u1'), bitorder='little').astype(int)
def verify(K, x, proof, C=8, body=852):
    M = num(proof[:body]); claim = proof[body:]; v, U = centres(claim); TC = table(1450/230, C)
    if not all(clear(P, y, U) for y in v): return None
    def get(F):
        nonlocal M; r = M & 65535; s = bisect.bisect_right(F, r)-1; M = (M >> 16)*(F[s+1]-F[s]) + r - F[s]; return s
    c = np.array([[get(TC)-C for _ in range(128)] + [0]*128]); z = np.array([get(TZ)-190 for _ in range(768)]).reshape(1, 3, 256)
    z2 = stretch(P, K.A, K.t, c, z, hinted(get))
    if M or (challenge(K, x, claim, c, z2) != c[0,:128] % 2).any(): return None
    return H(K.pk, x, 2, pack([value(P, y) for y in v], 34)).read(32).hex()
def cheat(K, x, den, branch, rng, C=8):
    """Proves the claim (Dot(k) + branch Q)/den, moving c[j] by den to flip its parity."""
    w = (dot(H(K.pk, x, 0, b'').uni(Q, 36, 256), K.k[None])[0] + branch*Q)//den
    claim = next(cl for n in range(30, 99) for cl in [pack(w >> 200-2*n, 2*n)] if all(clear(P, y, Q >> 2*n) for y in centres(cl)[0]))
    best = None
    for _ in range(150):                          # with a lean key, Stretch ignores c; take a z whose hints are cheap
        z = rng.integers(-1, 2, (1,3,256)); hs = []; c = np.zeros((1,256), int); c[0,:128] = -(den//2)
        z2 = stretch(P, K.A, K.t, c, z, hinted(lambda F: hs.append((F, 0)) or 0))
        cost = sum(16 - math.log2(F[1]) for F, _ in hs)
        if best is None or cost < best[0]: best = cost, z, z2, hs
        if den < 17: break
    _, z, z2, hs = best; c[0,:128] += den*((challenge(K, x, claim, c, z2) - c[0,:128]) % 2); TC = table(1450/230, C); M = 0
    for F, s in reversed([(TC, y+C) for y in c[0,:128]] + [(TZ, y+190) for y in z.ravel()] + hs):
        f = F[s+1]-F[s]; M = (M//f << 16) + M % f + F[s]
    n = max(852, (M.bit_length()+7)//8); return le(M, n) + claim, n
if __name__ == '__main__':
    K = keygen(bytes(range(32))); print('pk digest matches:', hashlib.sha256(K.pk).hexdigest().startswith('a03fd61e1d0620a5'))
    import re
    for h in re.findall('"([0-9a-f]{1770})"', open((str(__import__("pathlib").Path(__file__).resolve().parents[2]) + '/designs/d-lattice/vectors.json')).read()):
        if hashlib.sha256(bytes.fromhex(h)).hexdigest().startswith('b7172178fa1e'): print('vector 0 gives', verify(K, b'', bytes.fromhex(h)), flush=True); break
    rng = np.random.default_rng(1); keep = []
    for den, C in (3, 8), (15, 8), (17, 9):
        K = keygen(bytes(32), den, True); got = []
        for br in range(3):
            for tries in range(8):
                pr, n = cheat(K, b'x', den, br, rng, C); o = verify(K, b'x', pr, C, n)
                if o: got.append((pr[n:], o, n)); keep.append((den, K.pk, pr, o)); break
        print('denominator', den, 'bound on c', C, ': claims accepted', len({g[0] for g in got}), 'outputs', len({g[1] for g in got}), 'body bytes', [g[2] for g in got], flush=True)
    B = os.path.dirname(os.path.abspath(__file__)) + '/build'; os.makedirs(B, exist_ok=True); pickle.dump(keep, open(B + '/cheats.pkl', 'wb'))
