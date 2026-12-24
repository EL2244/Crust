"""The count of openings for AES trees (designs/d-symmetric/proofs.md, section 10), at d-symmetric's parameter sets, and a toy check of its Fact 3."""
import itertools, re, sys
from math import comb, lgamma, log, log2
import numpy as np
sys.dont_write_bytecode = True; HOME = (str(__import__("pathlib").Path(__file__).resolve().parents[2]) + "/designs/d-symmetric"); sys.path.append(HOME)
lf = lambda n: lgamma(n+1)/log(2); X = 2.**128
def tree(n, c, tau):
    "log2 of the openings of an ordinary and of an exceptional tree, the chance of being exceptional, and of being worse."
    N = 2**n; L = min(N//2, 512); M = next(m for m in range(1, 99) if 128+m*(128-c)-lf(m+1) <= -145)
    rare = lambda x: N*(M**4/2+1.5*M*M+3*(M**4+2*M*M)*L+1.2*L*L)/X+2**(128+n+x*(log2(L)+128-c)-lf(x))
    x = next(x for x in range(1, 999) if rare(x) <= 2**-70/tau)
    never = 2**(128+M*(128-c)-lf(M+1))+N*(M**6+78*M*M)/X/X
    return log2(N//L*(L+2*x+2*M)), log2(6*M*N), rare(x), never, M, x
def bound(tau, b, com):
    ts = [tree(b//tau+(i < b % tau), 8*com, tau) for i in range(tau)]
    return sum(t[0] for t in ts)+max(t[1]-t[0] for t in ts), log2(comb(tau, 2)*max(t[2] for t in ts)**2+sum(t[3] for t in ts)), ts[0][4:]
ROOM = (384+log2(6))/3
if __name__ == "__main__":
    from crtmask import dot, gadget
    print(f"The line check has room for B = {ROOM:.2f}")
    for line in open(HOME+"/calc.out"):
        if line[0] != " ": name = line.strip()
        m = re.match(r"  aes +within +(\S+) ms: (\d+) B.*tau=(\d+) b=(\d+) com=(\d+)", line)
        if not m: continue
        size, tau, b, com = map(int, m.groups()[1:]); B, e, Mx = bound(tau, b, com); need = next(c for c in range(com, 33) if c == 32 or bound(tau, b, c)[0] <= ROOM)
        G = gadget([b//tau+(i < b % tau) for i in range(tau)]); assert all(any(dot(g, c) for c in G["lift"]) for g in G["g"])     # no label is constant
        print(f"{name:22}{m[1]:>5} ms {size} B  tau={tau:2} b={b}  (M, x)={Mx}  B={B:.1f}  bad salts 2^{e:.1f}  ", "covered" if need == com else f"needs {need}-byte commitments, {size+tau*(need-com)} B")
    print("Largest tau covered at 17 bytes:", {b: max(t for t in range(5, 19) if bound(t, b, 17)[0] <= ROOM) for b in range(110, 119, 2)})
    # Fact 3 with 6-bit seeds, 8 leaves and a random function for each level. Without the index, coincidences spread.
    rng, T = np.random.default_rng(1), 1500000; sigma = lambda s: (s & 7 ^ s >> 3) | (s & 7) << 3
    for index in 1, 0:
        s = rng.integers(0, 64, (T, 1), dtype=np.uint8)
        for t in range(3):
            left = np.take_along_axis(rng.integers(0, 64, (T, 64), dtype=np.uint8), s ^ index*np.arange(2**t, dtype=np.uint8), 1) ^ sigma(s); s = np.hstack([left, left ^ s])
        u = np.ascontiguousarray((s ^ index*np.arange(8, dtype=np.uint8)).T); C = lambda r: itertools.combinations(u, r)
        print(f"index {'added' if index else 'left out'}: worst pair {max((a == b).mean() for a, b in C(2))*64:.2f}/X (bound 2), triple {max(((a == b) & (b == c)).mean() for a, b, c in C(3))*4096:.2f}/X^2 (bound 3),",
              f"two given arguments {max(np.bincount(a.astype(int)*64+b).max() for a, b in C(2))/T*4096:.2f}/X^2 (bound 3, noise about 0.3)")
