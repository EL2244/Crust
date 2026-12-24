"""Real proofs against proofs simulated from pk and the claim. The distinguisher is given every secret.
Degree 8, eight tests, both Stretch layers, and guards so tight that they drop most attempts."""
from fo import *
P = NS(d=8, T=8, n=[1,1,1,1,2], st=[(2**9,4,3),(2**11,8,2)], rad=[4,2], q=786433, D=1024, rows=1, G=16)
rng = np.random.default_rng(3); A, t, s, e = toykey(P, rng); Q, U = 2**16, 16
while True:
    b = rng.integers(Q, size=16); w = b @ s[-1].ravel() % Q; v = w//U*U + U//2
    if w - v == -U//2: break                      # the input is ground to the worst offset
V = np.concatenate([np.eye(1, 8, dtype=int), s[0], e[0], s[1], e[1], s[2]]); wt = np.array([4, 1] + [1/5]*7)[:,None]
N = (wt*V*V).sum(); S = N/0.69; mu = 1 + 2**-7; XV = np.stack([shift(V, j) for j in range(8)])
def gauss(nu, size, step=1, off=0):
    x = np.arange(-150, 151)*step + off; p = np.exp(-x*x/2/nu); return x[np.searchsorted(np.cumsum(p/p.sum()), rng.random(size))]
def draw(bits, direct=False):
    n = len(bits); c = np.where(bits, gauss(S/4, (n,8), 2, 1), gauss(S/4, (n,8), 2))
    m = gauss(5*S, (n,7,8)) if direct else gauss(S, (n,7,8)) + 2*gauss(S, (n,7,8))
    return np.concatenate([c[:,None], gauss(S, (n,1,8)), m], 1)
def expand(y):
    c = y[:,0]; hints = []
    def cut(i, k, u, W): r = (u - y[:,None,2+4*i+k])//W; hints.append(u//W - r); return r
    zs, ok = fan(P, A, t, c, stretch(P, A, t, c, y[:,1:2], cut)); phi = bind(P, A[-1], t[-1], c, zs)[:,:,0]
    psi = (zs.reshape(-1, 8, 16) @ b - c*v) % Q; o = c & 1
    ok &= keeps(phi % P.D, o[:,:,None], P.D) & keeps(psi % (P.G*U), o*U//2, P.G*U)
    return np.concatenate([(phi//P.D).reshape(-1, 64), psi//(P.G*U)], 1), ok, np.concatenate(hints, 1), phi % P.D, psi % (P.G*U)
def walk(y, bits, coin):
    ok = np.ones(len(y), bool); n = np.arange(1, 13)[:,None]; sg = -(-1.)**n
    for j in range(8):
        I = y.reshape(len(y), -1) @ (wt*XV[j]).ravel(); g = lambda n: (sg*np.exp(-(n*n*N + 2*n*abs(I))/2/S)).sum(0)
        away = g(n); back = np.where((-N <= I) & (I < N), g(-n), 1-away); u = rng.random(len(y))*mu
        if coin: away = back = .5
        y = y + (bits[:,j]*np.where(I >= 0, 1, -1)*np.where(u < away, 1, -1))[:,None,None]*XV[j]; ok &= (bits[:,j] == 0) | (u < away+back)
    return y, ok
def sample(mode, batches):
    acc = {}; changed = 0
    def put(k, x): x = x.astype(float); acc[k] = acc.get(k, 0) + np.array([len(x), x.sum(), (x*x).sum()])
    for _ in range(batches):
        bits = rng.integers(2, size=(2**13, 8))
        if mode == 'simulated': y = draw(bits, True); ok = rng.random(len(y)) < mu**-bits.sum(1)
        else: y0 = draw(0*bits); y, ok = walk(y0, bits, mode == 'coin')
        put('walk verdict', ok); y = y[ok]; o = bits[ok]; fm, g, h, phi, psi = expand(y)
        if mode != 'simulated':
            same = (expand(y0[ok])[0] == fm).all(1); changed += (g & ~same).sum()
            if mode == 'trial': g = same
        put('guard verdict', g); y, o, h, phi, psi = y[g], o[g], h[g], phi[g], psi[g]
        cV = np.tensordot(y[:,0]*o, XV, 1); I = y.reshape(len(y), -1) @ (wt*XV).reshape(8, -1).T
        put('z against c s_0', (y[:,1]*cV[:,1]).sum(1)); put('hints against c e', (h*cV[:,2:]).sum((1,2)))
        put('number of hints', abs(h).sum((1,2))); put('length of (c, z)', (wt*y*y)[:,:2].sum((1,2)))
        put('state along V', (o*(I*I/N/S - 1)).sum(1)); put('comb along V', (o*np.cos(np.pi*I/N)).sum(1))
        put('binding edges against e_7', ((np.minimum(phi, P.D-1-phi) < 2)*o[:,:,None]*(e[-1]**2 - (e[-1]**2).mean())).sum((1,2)))
        put('value edges against w - v', (o*I*((psi < U)*1 - (psi >= (P.G-1)*U))).sum(1))
    return acc, changed
import sys
sys.argv[1:] in ([], ["again"]) or sys.exit(print("usage: outsider.py [again]", file=sys.stderr) or 2)
again = bool(sys.argv[1:])  # "outsider.py again": the same key with fresh coins, and no controls
if again:
    rng = np.random.default_rng(33); x = np.arange(-150, 151); p = np.exp(-x*x/10/S)
    print(f'number of hints, in theory {abs(x) @ p/p.sum()*8*(3/128 + 1/64 + 2/256 + 1/64):.5f}', flush=True)
sim, _ = sample('simulated', 1024); mean = lambda a: a[1]/a[0]; var = lambda a: (a[2]/a[0] - mean(a)**2)/a[0]
for name, mode, n in ('As specified', 'real', 1024), ('Control: a coin for the walk', 'coin', 128), ('Control: trial verification for the guards', 'trial', 128):
    if again and mode != 'real': break
    acc, changed = sample(mode, n)
    print(name, '| attempts', n*2**13, 'proofs', int(acc['guard verdict'][1]), '| guards passed but first message changed:', changed)
    for k, a in acc.items(): print(f'  {k:28} real {mean(a):9.5f} simulated {mean(sim[k]):9.5f}  z = {(mean(a)-mean(sim[k]))/(var(a)+var(sim[k]))**.5:+.1f}', flush=True)
