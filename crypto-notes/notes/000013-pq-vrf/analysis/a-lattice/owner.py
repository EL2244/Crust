"""The best possible cheat for a given key and input, by listing every response and every claim.
Degree 4, four tests, |c| <= 2, ternary z and one free hint: 101,250 responses. A second output should get 1 challenge of 16."""
import itertools
from fo import *
rng = np.random.default_rng(2)
def params(**k): return NS(**{**dict(d=4, T=4, n=[1,1,1,2], st=[(256,4,2)], rad=[2,2], q=65537, D=64, rows=4, lQ=10, beta=2, G=2, J=3, C=2, margin=2, nobind=False), **k})
def expand_all(P, A, t):
    R = np.array(list(itertools.product(*[range(-P.C, P.C+1)]*P.d, *[(-1,0,1)]*P.d, (0,1)))); left = R[:,-1].astype(bool)
    def cut(i, k, u, W):                          # the hint goes to the first coefficient near an end
        rho = u % W; near = (np.minimum(rho, W-1-rho) < W//16).reshape(len(u), -1) & left[:,None]
        h = (near & (near.cumsum(1) == 1)).reshape(u.shape).astype(int); left[near.any(1)] = False
        return u//W + np.where(rho < W//2, -h, h)
    c = R[:,:P.d]; return c, fan(P, A, t, c, stretch(P, A, t, c, R[:,None,P.d:-1], cut))[0]
def lean(s, e):
    for x in s[:-1] + e: x *= 0
def make(P, kind):
    den = int(kind[-1]) if kind.startswith('denominator') else 1
    def edit(s, e):
        if kind != 'honest': lean(s, e)
        if kind == 'wraps mod p': s[-1][0,0] = 400
        if kind == 'noise near Delta': e[-2][0,0] = P.D//3
        if kind == 'Stretch errs': e[0][0,0] = 12
    A, t, s, e = toykey(P, rng, den, edit=edit)
    if kind == 'zero bytes': t = [0*x for x in t]; s[-1] *= 0
    if kind == 'random bytes': t = [rng.integers(q, size=x.shape) for x, (q,_,_) in zip(t, shapes(P))]
    if kind == 'tests cross': t[-2][0,2] = (t[-2][0,2] + P.D) % P.q
    if kind == 't_7 off by q/3': t[-1] = (t[-1] + P.q//3) % P.q
    if P.nobind: A[-1] *= 0; t[-1] *= 0
    return A, t, s[-1], den
def attack(P, kind, keys):
    Q = 2**P.lQ; top = []; second = []
    claims = [(v, U) for U in (32,16,8,4) for v in range(U//2, Q, U) if clear(P, v, U, P.margin)]
    for _ in range(keys):
        A, t, k, den = make(P, kind); c, zs = expand_all(P, A, t)
        cells = (bind(P, A[-1], t[-1], c, zs)//P.D).reshape(len(c), -1)
        g = np.unique(cells @ rng.integers(2**62, size=cells.shape[1]), return_inverse=True)[1]; par = (c & 1) @ 2**np.arange(4)
        live = np.bincount(np.unique(g*16+par) >> 4)[g] > 1; g, par, c, zs = g[live], par[live], c[live], zs[live].reshape(-1, 4, 8)
        for grind in 1, 16, 256:                  # the input is the best of so many at lying on a boundary
            b = rng.integers(Q, size=(grind, 8)); r = (b @ k.ravel())*max(1, P.J//den) % (Q >> P.beta)
            dz = (zs @ b[np.minimum(r, (Q >> P.beta)-r).argmin()] % Q).astype(np.int16); c16 = c.astype(np.int16); best = np.ones(4, int)
            for v, U in claims if len(g) else ():
                cell = np.ascontiguousarray(((dz - c16*v) & (Q-1)) >> (P.G*U).bit_length()-1, 'u1').view('u4')[:,0]
                x = np.sort((g << 32 | cell) << 4 | par); x = x[np.r_[True, x[1:] != x[:-1]]] >> 4
                o = value(P, v)
                while best[o] < len(x) and (x[best[o]:] == x[:-best[o]]).any(): best[o] += 1
            best.sort(); top.append(best[-1]); second.append(best[-2])
    print(f'  {kind:18} cases {len(top)}  best output {max(top):2}/16  second output {max(second):2}/16  broken {sum(s > 1 for s in second)}', flush=True)
if __name__ == '__main__':
    print('As specified')
    for kind in 'honest', 'zero bytes', 'random bytes', 'denominator 3', 'denominator 5', 't_7 off by q/3', 'wraps mod p', 'noise near Delta', 'Stretch errs', 'tests cross': attack(params(), kind, 20)
    for name, P, kind in (('J = 1', params(J=1), 'denominator 3'), ('bound on c raised by 1', params(C=3), 'denominator 5'),
            ('margin of clear halved', params(margin=1), 'honest'), ('no binding rows', params(nobind=True), 'noise near Delta')):
        print('Control:', name); attack(P, kind, 4)
