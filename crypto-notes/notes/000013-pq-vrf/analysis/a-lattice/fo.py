"""The lattice VRF at any size, written from SPEC.md alone. Responses are batched along axis 0."""
import numpy as np, hashlib, math
from types import SimpleNamespace as NS

CAT1 = NS(d=256, T=128, n=[3,4,9,9,9,9,36], st=[(2**15,4,6),(2**20,16,4)], rad=[4,4,4,2],
          q=2**48-5*2**27+1, D=2**25, rows=8, lQ=200, m=4, beta=34, G=2**13, J=45045)

def shift(f, j):                                  # X^j f
    g = np.roll(f, j, -1); g[..., :j] *= -1; return g

def mul(A, z, q):                                 # (r,c,d) times (b,c,d), mod q
    r, c, d = A.shape
    if d <= 16:
        M = np.stack([shift(A, j) for j in range(d)]).transpose(2,0,1,3).reshape(c*d, r*d)
        assert q*c*d*max(1, int(abs(z).max())) < 2**53
        return (z.reshape(-1, c*d).astype(float) @ M.astype(float)).astype(np.int64).reshape(-1, r, d) % q
    tw = np.exp(1j*np.pi*np.arange(d)/d); F = lambda x: np.fft.fft(x*tw)
    fa = [np.ascontiguousarray(F(A >> 12*i & 4095).transpose(2,1,0)) for i in range(4)]
    fz = [np.ascontiguousarray(F(x).transpose(2,0,1)) for x in (z & 4095, z >> 12)]
    out = 0
    for s in range(4, -1, -1):
        x = sum(fz[j] @ fa[s-j] for j in range(2) if 0 <= s-j < 4)
        out = (out*4096 + np.rint((np.fft.ifft(x.transpose(1,2,0))/tw).real).astype(np.int64)) % q
    return out

def lin(A, t, c, z, q): return mul(np.concatenate([t[:,None], A], 1), np.concatenate([c[:,None], z], 1), q)
def part(f, a, tau, r): return np.roll(f, -a*tau, -1) * (np.arange(f.shape[-1])//tau % r == 0)

def shapes(P):                                    # (modulus, rows, columns) of each layer
    k = [l for _,_,l in P.st] + P.rad; qs = [s[0] for s in P.st] + [P.q]*len(P.rad)
    return [(qs[i], k[i]*P.n[i+1], P.n[i]) for i in range(len(k))] + [(P.q, P.rows, P.n[-1])]

def layer(P, i, A, s, e, den=1):                  # t_(i+1); den = 1 is honest, and otherwise the key is s/den
    q = shapes(P)[i][0]; L = len(P.st)
    if i < L: _, B, l = P.st[i]; M = np.concatenate([q//B**k*s[i+1] for k in range(1, l+1)])
    elif i < L+len(P.rad):
        r = P.rad[i-L]; M = np.concatenate([P.D*part(s[i+1], a, math.prod(P.rad[:i-L]), r) for a in range(r)])
    else: M = 0
    return ((M + e[i] - mul(A, s[i][None], q)[0]).astype(object)*pow(den, -1, q) % q).astype(np.int64)

def stretch(P, A, t, c, z, cut):                  # cut(layer, block, u, W)
    for i, (q, B, l) in enumerate(P.st):
        phi = lin(A[i], t[i], c, z, q).reshape(len(c), l, -1, P.d); y = 0
        for k in range(l): y = y + B**k*(cut(i, k, (phi[:,k] - q//B**(k+1)*y) % q, q//B) % B)
        z = y - B**l*cut(i, l, y, B**l)
    return z

def keeps(u, h, W): return ((u >= h) & (u < W-h)).reshape(len(u), -1).all(1)

def fan(P, A, t, c, z):                           # returns z_j as (b,T,n,d), and the guards' verdict
    b, d, tau = len(c), P.d, 1; z = z[:,None]; ok = np.ones(b, bool)
    h = lambda tau: (c & 1).reshape(b, -1, tau).sum(1)[:,:,None,None]
    for i, r in enumerate(P.rad, len(P.st)):
        cj = np.stack([part(c, j, 1, tau) for j in range(tau)], 1)
        phi = lin(A[i], t[i], cj.reshape(-1, d), z.reshape(b*tau, -1, d), P.q).reshape(b, tau, -1, d)
        ok &= keeps(phi % P.D, h(tau), P.D)
        z = (phi//P.D).reshape(b, tau, r, -1, d//(r*tau), r, tau).transpose(0,5,1,3,4,2,6).reshape(b, r*tau, -1, d)
        tau *= r; ok &= keeps(z, h(tau), (P.q-1)//P.D)
    return z[:,:P.T], ok

def bind(P, A7, t7, c, zs):
    return (mul(A7, zs.reshape(-1, *zs.shape[2:]), P.q).reshape(len(c), P.T, -1, P.d) + c[:,:P.T,None,None]*t7) % P.q

def clear(P, v, U, G=None):
    G = P.G if G is None else G
    return (P.J*(v-G*U) << P.beta) >> P.lQ == (P.J*(v+G*U) << P.beta) >> P.lQ
def value(P, v): return (P.J*v % 2**P.lQ) >> (P.lQ-P.beta)

def toykey(P, rng, den=1, noise=1, edit=None):
    sh = shapes(P); A = [rng.integers(q, size=(r,c,P.d)) for q,r,c in sh]
    s = [rng.integers(-1, 2, (n,P.d)) for n in P.n]; e = [rng.integers(-noise, noise+1, (r,P.d)) for _,r,_ in sh]
    if edit: edit(s, e)
    return A, [layer(P, i, A[i], s, e, den) for i in range(len(sh))], s, e
