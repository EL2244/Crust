"""Upper bound on the chance of predicting the secret-walk VRF (proofs.md, section 6)."""
import numpy as np
from functools import lru_cache
from scipy.special import gammaln

def grid(lam):
    g = np.concatenate([np.arange(65.), np.ceil(2 ** (np.arange(6*16+1, lam*16+1) / 16))])
    return np.unique(g)

def logtail(mu, z):
    """ln P[sum of independent indicators with mean <= mu is >= z], from above."""
    with np.errstate(all="ignore"):
        a = np.where(z > mu*(1+1e-6), -(z*np.log(z/mu) - z + mu), 0.)
        b = np.where(z < 1e6, z*np.log(mu) - gammaln(z+1), 0.)
    return np.minimum(0., np.minimum(a, b))

def tails(Q, t, g):
    """M[a, b] >= P[G(g[a+1]) > g[b]], where G(m) counts the survivors of one table."""
    m = g[1:, None]; z = g[None, :-1] + 1
    c = np.minimum(np.minimum(z, Q), m)
    choices = np.minimum(c*(1 + np.log(m/c)), Q*(1 + np.log(t/Q)))
    l = np.minimum(choices + logtail(m*Q/t, z), logtail(m*(Q + (m-1)/2)/t, z))
    return np.where(z > m, 0., np.exp(np.minimum(l, 0.)))

def curves(Q, t, lam):
    """Yields (k, g, V) with V[a] >= P[an attacker with g[a] queries passes k tables]."""
    g = grid(lam); M = tails(Q, t, g); V = (g >= 1).astype(float); k = 0
    while True:
        k += 1
        V = np.maximum.accumulate(np.concatenate([[0.], np.minimum(1., M @ np.diff(V))]))
        yield k, g, V

@lru_cache(None)
def tables_needed(Q, t, lam=128):
    """Least k for which the bound is at most q/2^lam for every q."""
    for k, g, V in curves(Q, t, lam):
        if np.all(V[1:] <= (g[:-1] + 1) * 2.**-lam): return k
        if k > 400: return None
