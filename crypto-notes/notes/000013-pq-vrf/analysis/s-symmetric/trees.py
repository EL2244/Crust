"""The cheat's best list of leaf commitments, by exhaustion on 14-bit seeds and 128 leaves.
Counts every opening, ambiguous twigs included. 'cipher' is lean.c's tree on random permutations; 'no index' is a control."""
import numpy as np
rng = np.random.default_rng(7); L, DEPTH = 14, 7; M = 1 << L; S = np.arange(M); lo, hi = S & 127, S >> 7
SIGMA = (lo ^ hi) | lo << 7
def trial(kind, spare):
    E = [rng.permutation(M) for _ in range(DEPTH+3)]; C = (E[-1] ^ E[-2]) << spare | (E[-1] ^ E[-3]) % (1 << spare); amb = [0]*DEPTH
    def node(t, j):             # for each seed: class of its commitments, seeds in that class, openings below it
        x = S ^ j*(kind == "cipher")
        if t == DEPTH:
            _, c, n = np.unique(rng.integers(M << spare, size=M) if kind == "hash" else C[x], return_inverse=True, return_counts=True)
            return c, n[c], S*0+1
        a = rng.integers(M, size=M) if kind == "hash" else E[t][x] ^ SIGMA
        l, r = [v[a] for v in node(t+1, j)], [v[a ^ S] for v in node(t+1, j | 1 << t)]
        _, c, n = np.unique(l[0] << L | r[0], return_inverse=True, return_counts=True); amb[DEPTH-t] += (n > 1).sum()
        return c, n[c], l[2]*r[1]+r[2]*l[1]
    l, r = node(1, 0), node(1, 1)
    return l[2].max()*r[1].max()+r[2].max()*l[1].max(), *amb[1:4]
for spare in (2, 4, 8):
    for kind in ("hash", "cipher", "no index"):
        t = np.array([trial(kind, spare) for _ in range(40)])
        print(f"{spare} spare bits, {kind:8}: best count of openings, mean {t[:,0].mean():.1f}, worst {t[:,0].max()};"
              f" ambiguous classes a tree at heights 1, 2, 3: {t[:,1:].mean(0).round(2)}", flush=True)
