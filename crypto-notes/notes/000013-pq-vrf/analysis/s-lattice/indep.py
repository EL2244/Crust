"""A second implementation of designs/d-lattice/SPEC.md, for any parameter set. It shares no code with that folder.
The walk's odds are doubles. usage: indep.py vectors | run SET N ...   (runs.toml first builds build/ring.so)"""
import sys, json, math, hashlib, ctypes as C, bisect, functools, collections, numpy as np, mpmath as mp
from types import SimpleNamespace as NS
mp.mp.prec = 400; lib = C.CDLL("build/ring.so"); ptr = lambda a: C.c_void_p(a.ctypes.data); L_ = C.c_long; J = 45045
one = dict(cat=1,T=128,n=[3,4,9,9,9,9,36],wt=512,lay=[(15,4,6),(20,16,4)],lam=(5,10),step=(24,48),q=2**48-5*2**27+1,D=2**25,rad=[4,4,4,2],rows=8,cell=3,lQ=200,m=4,beta=34,G=2**13,var=1450,kap=230,Z=190,mu=7,body=852,most=99)
three = dict(cat=3,T=192,n=[4,6,14,14,14,14,48],wt=512,lay=[(14,4,6),(22,16,4)],lam=(4,14),step=(24,84),q=2**52-15*2**29+1,D=2**27,rad=[4]*4,rows=10,cell=4,lQ=256,m=8,beta=25,G=2**15,var=2188,kap=370,Z=234,mu=8,body=1256,most=254)
SETS = {"1": one, "3": three, "5": dict(three,cat=5,T=256,n=[6,8,17,17,17,17,63],wt=576,lay=[(16,4,7),(23,32,4)],lam=(7,19),step=(36,100),rows=13,lQ=328,beta=33,var=1830,kap=322,Z=214,body=1672,most=326),
  "quick": dict(one,step=(28,56),mu=9,body=880,var=1853,kap=294,Z=215), "patient": dict(one,step=(20,40),mu=5,body=821,var=1094,kap=174,Z=165),
  "bare": dict(one,wt=256,lam=(7,13),step=(24,44),rows=7,body=804,var=746,kap=118,Z=137)}
F1 = [31135,27894,24729,21684,18801,16114,13648,11420,9437,7701,6205,4934,3872,2999,2291,1726,1283,941,680,485,341,236,161,108,72,47,30,19,12,7,5,3]
le = lambda a, n: int(a).to_bytes(n, "little"); num = lambda b: int.from_bytes(b, "little"); ints = lambda b, n: [num(b[i:i+n]) for i in range(0, len(b), n)]
pack = lambda a, L: np.packbits((a.reshape(-1, 1) >> np.arange(L) & 1).astype(np.uint8), bitorder="little").tobytes()
unpack = lambda b, L: np.unpackbits(np.frombuffer(b, np.uint8), bitorder="little").reshape(-1, L).astype(np.int64) @ (1 << np.arange(L))
bigpack = lambda a, L: le(sum(x << L*i for i, x in enumerate(a)), len(a)*L//8)
def rot(a, j): return np.concatenate([-a[..., 256-j:], a[..., :256-j]], -1)
def part(f, a, tau, r): return np.roll(f, -a*tau, -1)*(np.arange(256)//tau % r == 0)
def table(v, c):
    g = [mp.exp(-s*s/(2*v)) for s in range(-c, c+1)]; t = sum(g); f = [1 + int((65535-2*c)*x/t) for x in g]; f[c] += 65536 - sum(f); return [0] + np.cumsum(f).tolist()
def tails(v):
    g = [mp.exp(-s*s/(2*v)) for s in range(1200)]; t = 2*sum(g) - 1; o, s = [], 0
    for x in g[:0:-1]: s += 2*x/t; o.append(int(s*2**127))
    return [x for x in o if x]
gauss = lambda tab, us: np.array([(len(tab) - bisect.bisect_right(tab, u >> 1))*(1 - 2*(u & 1)) for u in us])
class VRF:
    def __init__(s, P):
        s.__dict__.update(P); q = s.q; s.p = (q-1)//s.D; s.Q = 1 << s.lQ; s.qs = [1 << l[0] for l in s.lay] + [q]*5
        s.R = [x*n for x, n in zip([l[2] for l in s.lay] + s.rad, s.n[1:])] + [s.rows]
        g = next(y for y in (pow(x, (q-1)//512, q) for x in range(2, 99)) if pow(y, 256, q) == q-1); w = [pow(g, int(f"{k:08b}"[::-1], 2), q) for k in range(256)]
        s.w = [(np.array(x, np.uint64), np.array([(y << 64)//q for y in x], np.uint64)) for x in (w, [pow(y, -1, q) for y in [256] + w[1:]])]
        s.A = [s.matrix(s.xof(0, bytes([i+1])), i) for i in range(6)]; v = mp.mpf(s.var)
        s.Fc, s.Fz, s.Gc, s.Gz = table(v/s.kap, 8), table(v, s.Z), tails(v/4/s.kap), tails(v); s.log = collections.Counter()
    def xof(s, tag, d): return (hashlib.shake_128 if s.cat == 1 else hashlib.shake_256)(b"FanOutVRF" + bytes([s.cat, tag]) + d)
    def H(s, x, tag, d, n): h = s.pre.copy(); h.update(le(len(x), 8) + x + bytes([tag]) + d); return h.digest(n)
    def fwd(s, a): a = np.ascontiguousarray(a % s.q); lib.ntt(ptr(a), L_(a.size//256), L_(s.q), *map(ptr, s.w[0])); return np.ascontiguousarray(a.transpose(0, 2, 1))
    def mul(s, A, z, i):
        z = s.fwd(z); o = np.empty((len(z), len(A), 256), np.int64); lib.mat(ptr(o), ptr(A), ptr(z), L_(len(z)), L_(len(A)), L_(A.shape[2]), L_(s.q)); lib.intt(ptr(o), L_(o.size//256), L_(s.q), *map(ptr, s.w[1]))
        return o if i > 1 else (o - s.q*(o > s.q//2)) % s.qs[i]
    def matrix(s, h, i):
        L = (s.qs[i]-1).bit_length(); k = -(-L//8); n = s.R[i]*s.n[i]*256; a = np.frombuffer(h.digest(k*(n+200)), np.uint8).reshape(-1, k) @ (1 << 8*np.arange(k)) & (1 << L) - 1
        return s.fwd(a[a < s.qs[i]][:n].reshape(s.R[i], -1, 256))
    def keygen(s, seed):
        s.seed = seed; n = 256*s.n[0]; b = s.xof(1, seed).digest(500000); w, f = s.wt, []
        for i, u in zip(range(n, 0, -1), ints(b[:24*n], 24)): t = (u >> 1)*i >> 191 < w; w -= t; f.append(t*(1 - 2*(u & 1)))
        t = np.frombuffer(b[24*n:], np.uint8); t = t[t < 255].astype(np.int64) % 3 - 1; v = [x.reshape(-1, 256) for x in np.split(t, 256*np.cumsum(s.n[1:] + s.R))[:-1]]
        S, E, pk = [np.array(f).reshape(-1, 256)] + v[:6], v[6:], b""
        for i in range(7):
            M = 0 if i == 6 else np.concatenate([s.qs[i]//s.lay[i][1]**(d+1)*S[i+1] for d in range(s.lay[i][2])] if i < 2 else [s.D*part(S[i+1], a, 4**(i-2), s.rad[i-2]) for a in range(s.rad[i-2])])
            pk += pack((M + E[i] - s.mul(s.A[i] if i < 6 else s.matrix(s.xof(2, pk), 6), S[i][None], i)[0]) % s.qs[i], (s.qs[i]-1).bit_length())
        s.k = S[6]; s.V = np.concatenate([np.eye(1, 256, dtype=np.int64), S[0], E[0], S[1], E[1], S[2]]); a, b = (1 + l*l for l in s.lam)
        s.W = np.repeat([s.kap*a*b, a*b, b, a], [1, s.n[0], s.R[0] + s.n[1], s.R[1] + s.n[2]])[:, None]; s.S = s.var*a*b; s.N = int((s.W*s.V**2).sum()); s.load(pk); return pk
    def load(s, pk):
        s.pre, s.K, at = s.xof(3, pk), [], 0
        for i in range(7):
            L = (s.qs[i]-1).bit_length(); t = unpack(pk[at:at + 32*L*s.R[i]], L); assert t.max() < s.qs[i]
            s.K.append(np.concatenate([s.fwd(t.reshape(-1, 1, 256)), s.A[i] if i < 6 else s.matrix(s.xof(2, pk[:at]), 6)], 2)); at += 32*L*s.R[i]
        assert at == len(pk)
    def input(s, x):
        k = s.lQ//8; b = np.frombuffer(s.H(x, 0, b"", k*256*s.n[6]), np.uint8).reshape(-1, 256, k); d = np.arange(s.m) - np.arange(256)[:, None]
        s.b = (b[:, d % 256]*np.where(d < 0, -1., 1.)[..., None]).reshape(256*s.n[6], -1)
    def dot(s, z): return [[sum(y << 8*i for i, y in enumerate(a)) % s.Q for a in r] for r in (z.reshape(len(z), -1).astype(float) @ s.b).astype(np.int64).reshape(len(z), s.m, -1).tolist()]
    def out(s, x, w): return s.H(x, 2, bigpack([J*a % s.Q >> s.lQ - s.beta for a in w], s.beta), 32)
    def centres(s, claim):
        P = 8*len(claim)//s.m; U = s.Q >> P; v = [(num(claim) >> P*i) % 2**P*U + U//2 for i in range(s.m)]
        return v, U, all(J*(a - s.G*U) >> s.lQ - s.beta == J*(a + s.G*U) >> s.lQ - s.beta for a in v)
    def stretch(s, c, z, cut):
        for i, (e, B, l) in enumerate(s.lay):
            q = 1 << e; y = 0
            for d, f in enumerate(s.mul(s.K[i], np.vstack([c, z])[None], i).reshape(l, -1, 256)): y = y + B**d*(cut((f - q//B**(d+1)*y) % q, q//B, i) % B)
            z = y - B**l*cut(y, B**l, i)
        return z
    def near(s, u, W, i): r = u % W; return np.minimum(r, W-1-r)//s.step[i], np.where(r < W//2, -1, 1)
    def masked(s, y, syms=None):
        at = 1 + s.n[0]
        def cut(u, W, i):
            nonlocal at; f = (u - y[at:at+len(u)])//W; at += len(u)
            if syms is not None:
                k, way = s.near(u, W, i); h = (f - u//W)*way
                syms.extend([None] if ((h != 0) & ((h != 1) | (k > 31))).any() else [([0, 65536 - F1[a], 65536], b) for a, b in zip(k[k < 32].tolist(), h[k < 32].tolist())])
            return f
        return s.stretch(y[0], y[1:at], cut)
    def expand(s, c, z, claim):
        """The first message, the guard's verdict, and the T long responses."""
        z = z[None]; ok = True; h = lambda t: (c & 1).reshape(-1, t).sum(0)[:, None, None]; keeps = lambda x, h, W: bool(((x >= h) & (x < W - h)).all())
        def layer(i, t): cs = np.zeros((t, 1, 256), np.int64); cs[:, 0, ::t] = c.reshape(-1, t).T; return s.mul(s.K[i], np.concatenate([cs[:len(z)], z], 1), i)
        for i, r in enumerate(s.rad):
            t = 4**i; f = layer(i+2, t); z = (f//s.D).reshape(t, r, s.n[i+3], -1, r, t).transpose(4, 0, 2, 3, 1, 5).reshape(r*t, -1, 256); ok &= keeps(f & s.D-1, h(t), s.D) and keeps(z, h(r*t), s.p)
        z = z[:s.T]; f = layer(6, 256); ok &= keeps(f & s.D-1, h(256)[:s.T], s.D); v, U, _ = s.centres(claim); GU = s.G*U
        psi = [((a - cj*b) % s.Q, cj % 2*U//2) for cj, row in zip(c.tolist(), s.dot(z)) for a, b in zip(row, v)]; ok &= all(g <= a % GU < GU - g for a, g in psi)
        return le(len(claim), 2) + claim + (f//s.D).view(np.uint8).reshape(-1, 8)[:, :s.cell].tobytes() + b"".join(le(a - a % GU, s.lQ//8) for a, _ in psi), ok, z
    def bits(s, x, m): return np.unpackbits(np.frombuffer(s.H(x, 1, m, s.T//8), np.uint8), bitorder="little")
    def walk(s, y, bits, us):
        n = np.arange(1, 25); sg = (-1.)**(n+1)
        for j in np.flatnonzero(bits):
            V = rot(s.V, j); I = int((y*V*s.W).sum()); g = lambda n: sg @ np.exp(-(n*n*s.N + 2*n*abs(I))/2/s.S); away = g(n); back = g(-n) if -s.N <= I < s.N else 1 - away; u = us[j]*(1 + 2.**-s.mu)/2**128
            if u >= away + back: return None
            y = y + (1 if I >= 0 else -1)*(1 if u < away else -1)*V
        return y
    def code(s, syms):
        if None in syms: return None
        M = 0
        for F, a in syms[::-1]: hi, lo = divmod(M, F[a+1] - F[a]); M = (hi << 16) + lo + F[a]
        return le(M, s.body) if M.bit_length() <= 8*s.body else None
    def prove(s, x, rnd):
        s.input(x); w = s.dot(s.k[None])[0]; s.output = s.out(x, w); n0 = 256*s.n[0]; nm = s.V.size - 256 - n0; lam = np.repeat(s.lam, [256*(s.R[i] + s.n[i+1]) for i in (0, 1)])
        claim = next(c for c in (bigpack([a >> s.lQ - 8*n//s.m for a in w], 8*n//s.m) for n in range(1, s.most+1)) if s.centres(c)[2])
        for a in range(4096):
            s.log["attempts"] += 1; u = ints(s.H(x, 3, s.seed + rnd + le(a, 2), 16*(2*s.T + n0 + 2*nm)), 16); g = gauss(s.Gz, u[s.T:-s.T])
            y0 = np.concatenate([2*gauss(s.Gc, u[:s.T]), np.zeros(256 - s.T, np.int64), g[:n0], g[n0::2] + lam*g[n0+1::2]]).reshape(-1, 256)
            m0, _, z0 = s.expand(y0[0], s.masked(y0), claim); y = s.walk(y0, s.bits(x, m0), u[-s.T:])
            if y is None: s.log["walk"] += 1; continue
            if abs(y[0]).max() > 8 or abs(y[1:1+s.n[0]]).max() > s.Z: s.log["bound"] += 1; continue
            syms = [(s.Fc, t + 8) for t in y[0, :s.T].tolist()] + [(s.Fz, t + s.Z) for t in y[1:1+s.n[0]].ravel().tolist()]; m1, ok, z1 = s.expand(y[0], s.masked(y, syms), claim)
            if not ok: s.log["guard"] += 1; s.log["guard, but would verify"] += m0 == m1; continue
            assert m0 == m1 and (z1 - z0 == (y - y0)[0, :s.T, None, None]*s.k).all()                    # Lemma 4
            body = s.code(syms); s.syms = syms
            if body: return body + claim
            s.log["code"] += 1
    def decode(s, body):
        M = num(body)
        def read(F): nonlocal M; r = M & 65535; a = bisect.bisect_right(F, r) - 1; M = (M >> 16)*(F[a+1] - F[a]) + r - F[a]; return a
        c = np.array([read(s.Fc) - 8 for _ in range(s.T)] + [0]*(256 - s.T)); z = np.array([read(s.Fz) - s.Z for _ in range(256*s.n[0])]).reshape(-1, 256)
        def cut(u, W, i): k, way = s.near(u, W, i); h = 0*u; h[k < 32] = [read([0, 65536 - F1[a], 65536]) for a in k[k < 32].tolist()]; return u//W + way*h
        z = s.stretch(c, z, cut); return c, z, M
    def verify(s, x, proof):
        claim = proof[s.body:]
        if not 0 < len(claim) <= s.most or not s.centres(claim)[2]: return None
        c, z, M = s.decode(proof[:s.body])
        if M: return None
        s.input(x); return s.out(x, s.centres(claim)[0]) if (s.bits(x, s.expand(c, z, claim)[0]) == c[:s.T] % 2).all() else None
if __name__ == "__main__":
    X = bytes.fromhex
    sys.argv[1:] == ["vectors"] or len(sys.argv) > 2 and sys.argv[1] == "run" and len(sys.argv) % 2 == 0 or sys.exit(print(__doc__, file=sys.stderr) or 2)
    if sys.argv[1] == "vectors":
        for name, t in json.load(open("../../designs/d-lattice/vectors.json")).items():
            v = VRF(SETS[name]); pk = v.keygen(X(t["seed"])); E = t.get("edges", [])
            same = hashlib.sha256(pk).hexdigest() == t["pk_sha256"]; good = sum(v.prove(X(a["x"]), X(a["rnd"])) == X(a["proof"]) and v.verify(X(a["x"]), X(a["proof"])) == v.output == X(a["output"]) for a in t["proofs"])
            edges = sum(v.verify(X(a["x"]), X(a["proof"])) == (a["output"] and X(a["output"])) for a in E)
            print("category", name, "key", len(pk), same, "; proofs equal and verified:", good, "of", len(t["proofs"]), "; edges", edges, "of", len(E), flush=True); assert same and good == len(t["proofs"]) and edges == len(E)
    else:
        for name, n in zip(sys.argv[2::2], map(int, sys.argv[3::2])):
            v = VRF(SETS[name]); good = size = 0
            for i in range(n):
                if i % 5 == 0: pk = v.keygen(hashlib.sha256(f"review {name} {i}".encode()).digest())
                x = le(i, 4); pr = v.prove(x, bytes(32)); good += v.verify(x, pr) == v.output; size += len(pr)
            print(name, f"{good} of {n} verified, mean {size/n:.1f} B, key {len(pk)}, attempts {v.log['attempts']/n:.2f}", dict(v.log), flush=True); assert good == n
