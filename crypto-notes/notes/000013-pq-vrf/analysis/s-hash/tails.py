"""Mean proofs for verifiers that keep the earlier proofs, and the walk's bound, for d-hash; nothing is imported from that folder."""
import math
import numpy as np
from scipy.special import gammaln
rng = np.random.default_rng(0)
for l, first in ((0, 16), (10, 32)):
    tot = cnt = 0
    for _ in range(200):
        s = np.flatnonzero(rng.random(2**20) < 1e-3) >> l
        tot += first*len(s)+32*(20-l+sum(max(0, int(v).bit_length()-1) for v in s[1:] ^ s[:-1])); cnt += len(s)
    print("follower, chain 2^%d: %.1f B" % (l, tot/cnt))

# The walk, in logarithms and without differences: V'(m) <= sum over cells of Pr[G(m) >= low end] * V(high end), cut at the best pivot.
g = np.unique(np.concatenate([np.arange(1., 129), np.ceil(2**np.arange(7, 128.01, 1/12))])); low = np.concatenate([[1.], g[:-1]+1])
def tail(mu, z):
    r = z/mu; c = np.where(r > 1.001, -mu*(r*np.log(r)-r+1), 0.)
    return np.minimum(c, np.where(z < 1e4, z*np.log(mu)-gammaln(z+1), 0.))
for lq, a, k in ((2, 10, 17), (2, 6, 35), (10, 20, 14), (10, 14, 35), (20, 26, 23)):
    Q, t = 2.**lq, 2.**a; m = g[:, None]; z = low[None, :]; c = np.minimum(np.minimum(Q, z), m)
    P = np.minimum(np.minimum(gammaln(t+1)-gammaln(Q+1)-gammaln(t-Q+1), c*(1+np.log(m/c)))+tail(m*Q/t, z), tail(m*(Q+(m-1)/2)/t, z))
    P = np.where(z > m, -np.inf, np.minimum(P, 0)); V = np.zeros(len(g)); out = []
    for i in range(1, k+2):
        rest = np.logaddexp.accumulate((P+V)[:, ::-1], axis=1)[:, ::-1]
        V = np.maximum.accumulate(np.minimum(0, np.logaddexp(np.concatenate([[-np.inf], V[:-1]]), rest).min(axis=1)))
        if i >= k-1: out.append("k=%d: %.1f" % (i, (np.log(low)-V).min()/math.log(2)))
    print(f"walk Q=2^{lq} t=2^{a}: bits of q/advantage", out, " plain search", k*(a-lq), flush=True)
