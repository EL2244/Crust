"""Prices the LWE instances of the lattice VRF. See lattice.md for the interface, the models and the validation.

    import sys; sys.path.insert(0, "model"); import lattice as L
    e = L.mlwe(256, 4, 2**20, L.ternary(), L.ternary(), samples=36)
    print(e); e.beta, e.margin(1), e.binding(1)

All costs are base-2 logarithms. Lattice attacks are in core-SVP units, the other attacks in gates.
"""
from dataclasses import dataclass, field
from functools import lru_cache
from math import comb, cos, e as E, exp, floor, inf, isqrt, lgamma, log, log2, pi, sin, sqrt

import numpy as np
from scipy import special as sp

C_SIEVE, Q_SIEVE, SIEVE_OUT = 0.292, 0.265, 0.2075  # exponents of a sieve's time and of its list, as in ePrint 2015/1092
SLICER = 0.234                    # exponent of batch decoding, for each target (ePrint 2020/120, 2025/1910)
OMEGA = 2.0                       # exponent of linear algebra in the algebraic attack
GATES = {1: 143, 3: 207, 5: 272}  # NIST's classical gate counts for key search on AES
MIN_BETA = 40                     # every easier instance is reported as block size 40
LN2 = log(2)
_MANY = 2 ** 400


# ---------------------------------------------------------------- distributions

@dataclass(frozen=True)
class Dist:
    """Distribution of one coefficient. The attacker is assumed to centre it."""
    kind: str
    sigma: float
    support: float = inf  # number of possible values
    pmf: tuple = ()       # probabilities of consecutive integers, where they are few and unequal
    weight: int = 0       # sparse only: nonzero coefficients in the whole vector

    @property
    def entropy(self):
        if self.pmf:
            return -sum(p * log2(p) for p in self.pmf if p > 0)
        return log2(self.sigma) + log2(2 * pi * E) / 2 if self.kind in ("gauss", "binomial") else log2(self.support)


def from_pmf(probs, kind="pmf"):
    """Any distribution, given by the weights of consecutive integers."""
    t = sum(probs)
    p = tuple(x / t for x in probs)
    mu = sum(i * x for i, x in enumerate(p))
    return Dist(kind, sqrt(sum((i - mu) ** 2 * x for i, x in enumerate(p))), sum(x > 0 for x in p), p)


@lru_cache(4096)
def gauss(sigma):
    """Discrete Gaussian whose standard deviation is sigma (not the width s = sigma sqrt(2 pi))."""
    if sigma <= 0:
        raise ValueError("sigma must be positive")
    if sigma > 8:
        return Dist("gauss", sigma)
    xs = range(-int(10 * sigma) - 2, int(10 * sigma) + 3)
    make = lambda s: from_pmf([exp(-x * x / (2 * s * s)) for x in xs])
    lo, hi = sigma, max(sigma, 0.8)
    while hi - lo > 1e-7:  # below 0.8 the parameter and the standard deviation differ
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if make(mid).sigma < sigma else (lo, mid)
    return Dist("gauss", sigma, inf, make(hi).pmf)


def interval(size):
    """Uniform on 'size' consecutive integers."""
    if size < 2:
        raise ValueError("a distribution needs at least two values")
    return Dist("interval", sqrt((size * size - 1) / 12) if size < 2 ** 400 else isqrt(int(size) ** 2 // 12), int(size))


def uniform(eta):
    """Uniform on [-eta, eta]."""
    return interval(2 * int(eta) + 1)


def binary():
    return interval(2)


def ternary():
    return interval(3)


def binomial(eta):
    """Centred binomial on [-eta, eta], as in ML-KEM."""
    if eta > 128:
        return Dist("binomial", sqrt(eta / 2), 2 * eta + 1)
    return from_pmf([comb(2 * eta, i) for i in range(2 * eta + 1)], "binomial")


def sparse(h, signed=True):
    """Exactly h nonzero coefficients (+-1, or 1 if not signed) in the whole vector."""
    return Dist("sparse", 0.0, 3 if signed else 2, (), int(h))


UNIFORM = Dist("modq", inf)  # uniform modulo q


def _resolve(x, count, q):
    if isinstance(x, str):
        x = {"uniform": UNIFORM, "binary": binary(), "ternary": ternary()}[x]
    elif not isinstance(x, Dist):
        x = gauss(float(x) if x < 2 ** 400 else x)
    if x.kind == "sparse":
        if not 0 < x.weight <= count - (x.support == 2):
            raise ValueError("the weight of a sparse vector must be positive and fit its length")
        r = x.weight / count
        d = from_pmf((r / 2, 1 - r, r / 2) if x.support == 3 else (1 - r, r))
        return Dist("sparse", d.sigma, x.support, d.pmf, min(x.weight, count))
    if x.kind == "modq" or (x.kind == "interval" and x.support >= q) or x.sigma >= q:
        return Dist("modq", int(q), int(q))
    return x


def _fourier(d, q):
    """|E exp(2 pi i x / q)|."""
    if d.pmf:
        return abs(sum(p * complex(cos(2 * pi * i / q), sin(2 * pi * i / q)) for i, p in enumerate(d.pmf)))
    if d.kind == "interval":
        r = d.support / q
        return abs(sin(pi * r) / (d.support * sin(pi / q) if q < 2 ** 40 else pi * r))
    return exp(-2 * (pi * d.sigma / q) ** 2)


# ---------------------------------------------------------------- results

@dataclass
class Estimate:
    problem: str
    beta: float                                  # block size of the primal attack
    lattice: dict = field(default_factory=dict)  # attack -> {"bits": classical core-SVP, ...}
    other: dict = field(default_factory=dict)    # attack -> {"bits": gates, ...}
    warnings: list = field(default_factory=list)

    classical = property(lambda s: C_SIEVE * s.beta)
    quantum = property(lambda s: Q_SIEVE * s.beta)
    best_lattice = property(lambda s: min([a["bits"] for a in s.lattice.values()], default=inf))
    best_other = property(lambda s: min([a["bits"] for a in s.other.values()], default=inf))
    category = property(lambda s: next((c for c in (5, 3, 1) if s.meets(c)), 0))

    def margins(self, cat=1):
        """Bits to spare against each attack at category 1, 3 or 5."""
        ref = reference(cat)
        out = {k: a["bits"] - (ref.best_lattice if k in _REFINED else ref.classical) for k, a in self.lattice.items()}
        out.update({k: a["bits"] - GATES[cat] for k, a in self.other.items()})
        return out

    def margin(self, cat=1):
        return min(self.margins(cat).values())

    def binding(self, cat=1):
        """The attack with the least margin."""
        m = self.margins(cat)
        return min(m, key=m.get)

    def meets(self, cat=1):
        return bool(self.margin(cat) >= -1e-9)

    def __str__(self):
        rows = [f"{self.problem}: block size {self.beta}, core-SVP {self.classical:.1f} classical and "
                f"{self.quantum:.1f} quantum, category {self.category} "
                f"(category 1 margin {self.margin(1):+.1f} bits, set by {self.binding(1)})"]
        for unit, group in (("core-SVP", self.lattice), ("gates", self.other)):
            for k, a in group.items():
                rest = ", ".join(f"{x}={y:.1f}" if isinstance(y, float) else f"{x}={y}" for x, y in a.items() if x != "bits")
                rows.append(f"  {k:15s}{a['bits']:7.1f} {unit:9s}{rest}")
        return "\n".join(rows + ["  warning: " + w for w in self.warnings])

    __repr__ = __str__


_REFINED = ("dual", "dual_hybrid", "primal_hybrid")  # compared with the cheapest lattice attack on ML-KEM


@lru_cache(None)
def reference(cat):
    """ML-KEM-512, -768 or -1024 in this estimator, as the baseline for margins.

    The hybrid formulas grant free memory, and the dual hybrid also an ideal quantiser and a disputed heuristic. So their
    figures serve only for comparison, and are not estimates of ML-KEM's security.
    """
    k, eta = {1: (2, 3), 3: (3, 2), 5: (4, 2)}[cat]
    return mlwe(256, k, 3329, binomial(eta), binomial(eta), k + 1)


def _least(ok, lo, hi):
    if hi < lo or not ok(hi):
        return None
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if ok(mid) else (mid + 1, hi)
    return lo


# ---------------------------------------------------------------- lattice attacks on LWE
# An instance is (n, lq, c1, l1, c2, l2): n unknowns, log2 q, and c1 short coordinates of deviation 2^l1 followed by
# c2 of deviation 2^l2 >= 2^l1. Secret and error are alike here (normal form), and each is scaled to deviation 1.

def log_delta(b):
    """log2 of the root Hermite factor of BKZ with block size b."""
    lg = np.log2 if isinstance(b, np.ndarray) else log2
    return (lg(pi * b) / b + lg(b / (2 * pi * E))) / (2 * (b - 1))


def _primal(n, lq, c1, l1, c2, l2, embed=1):
    """Least b with sqrt(b) <= delta^(2b-d-1) vol^(1/d) for some d [ADPS16]; returns (b, d) or None."""
    def slack(b):
        ld, best = log_delta(b), (-inf, 0)
        for lo, hi, l, a in ((n + 1, c1, l1, n * lq), (max(n + 1, c1), c1 + c2, l2, n * lq + c1 * (l1 - l2))):
            lo = max(lo, b - embed if b > MIN_BETA else 0)
            if lo <= hi:
                kept = min(hi, max(lo, round(sqrt(max(0, a + embed * (lq - l)) / ld)) - embed))
                d = kept + embed
                best = max(best, ((2 * min(b, d) - d - 1) * ld + (kept * (lq - l) - a) / d - log2(min(b, d)) / 2, d))
        return best
    b = _least(lambda b: slack(b)[0] >= 0, MIN_BETA, max(MIN_BETA, min(c1 + c2 + embed, 10 ** 6)))
    return None if b is None else (b, slack(b)[1])


def _tail(n, lq, c1, l1, c2, l2, b):
    """log2 of the last Gram-Schmidt length after BKZ-b at the best dimension d, and d. Takes arrays."""
    ld, best, dim = log_delta(b), -np.inf, 1.0
    for lo, hi, l, a in ((n + 1, c1, l1, n * lq), (np.maximum(n + 1, c1), c1 + c2, l2, n * lq + c1 * (l1 - l2))):
        lo = np.maximum(lo, np.where(b > MIN_BETA, b, 0))
        d = np.maximum(1, np.minimum(hi, np.maximum(lo, np.sqrt(np.maximum(a, 0) / ld))))
        v = np.where(lo <= hi, lq - l - a / d - (d - 1) * ld, -30.0)
        best, dim = np.maximum(best, v), np.where(v > best, d, dim)
    return np.clip(best, -30, 200), dim


def _dual(inst, top):
    """The distinguishing attack of [ADPS16]."""
    b = np.arange(max(MIN_BETA, top // 2), top + 30, dtype=float)
    log_eps = -2 * pi ** 2 * 4.0 ** -_tail(*inst, b)[0] / LN2
    cost = C_SIEVE * b + np.maximum(0, -2 * log_eps - SIEVE_OUT * b)
    i = int(cost.argmin())
    return {"bits": float(cost[i]), "beta": int(b[i])}


def _lbinom(a, b):
    ok = (b >= 0) & (b <= a)
    a, b = np.where(ok, a, 0), np.where(ok, b, 0)
    return np.where(ok, (sp.gammaln(a + 1) - sp.gammaln(b + 1) - sp.gammaln(a - b + 1)) / LN2, -np.inf)


def _guesses(dist, count, ks):
    """Ways to guess k of 'count' coordinates: k, log2 list size, -log2 chance that it holds them, log2 sigma of the rest."""
    k = ks[:, None]
    if dist.kind == "sparse" and dist.weight <= 0.4 * count:
        h = dist.weight
        w = np.arange(min(h, 100), dtype=float)[None, :]
        g = np.logaddexp2.accumulate(_lbinom(k, w) + w * (dist.support - 2), axis=1)
        p = -np.logaddexp2.accumulate(_lbinom(k, w) + _lbinom(count - k, h - w) - _lbinom(count, h), axis=1)
        r = np.minimum((h - w) / (count - k), 0.5)
        l = np.log2(r if dist.support == 3 else r * (1 - r)) / 2
        keep = np.isfinite(p) & (w <= np.ceil(h * k / count))
    else:  # the list is the typical set of a tilted distribution; the last tilt guesses the likeliest value alone
        if dist.pmf:
            pm = np.array([x for x in dist.pmf if x > 1e-12])
            t = (pm / pm.max())[None, :] ** np.array([1, 1.15, 1.3, 1.5, 1.75, 2, 2.5, 3, 4, 6, 24.0])[:, None]
            t /= t.sum(1, keepdims=True)
            h, kl = sp.entr(t).sum(1) / LN2, sp.rel_entr(t, pm).sum(1) / LN2
        else:
            h, kl = np.array([dist.entropy]), np.zeros(1)
        g, p = k * h, k * np.maximum(kl, 0)
        l, keep = np.full(g.shape, log2(dist.sigma)), np.ones(g.shape, bool)
    return [np.broadcast_to(x, g.shape)[keep][:, None] for x in (k, g, p, l)]


# Integrals, over log2 of a Gram-Schmidt length, of the bits lost to Babai's algorithm and to meet-in-the-middle.
_U = np.linspace(-30, 30, 3001)
_R = 2.0 ** _U / sqrt(2)
_integral = lambda f: (np.cumsum(f[::-1])[::-1] - f / 2) * (_U[1] - _U[0])
_BABAI = _integral(-np.log2(sp.erf(_R / 2)))
_MITM = _integral(-np.log2(sp.erf(_R) + np.expm1(-_R * _R) / (_R * sqrt(pi))))


def _primal_hybrid_cost(inst, ring, k, g, p, l, b):
    n, lq, c1, _, c2, l2 = inst
    last, d = _tail(n - k, lq, c1 - k, l, c2, l2, b)
    slope = 2 * log_delta(b)
    loss = lambda t, skip: np.maximum(0, np.interp(last + skip * slope, _U, t) - np.interp(last + d * slope, _U, t)) / slope
    # The rotations of a ring secret are further tries that share one reduced basis.
    total = lambda search, fail: np.logaddexp2(C_SIEVE * b + np.maximum(0, fail - log2(ring)), search + fail)
    out = {"babai": total(g, p + loss(_BABAI, 0)), "mitm": total(g / 2, p + loss(_MITM, 0))}
    # Batch decoding in the last eta dimensions, the fewest in which the projected error is below the Gaussian heuristic.
    eta = np.maximum(MIN_BETA, 2 * (log2(2 * pi * E) / 2 - last) / slope + 1)
    eta = np.maximum(MIN_BETA, eta - np.log2(pi * eta) / eta / slope)
    out["slicer"] = np.where(eta <= d, total(np.maximum(C_SIEVE * eta, g + SLICER * eta), p + loss(_BABAI, eta)), np.inf)
    return out


def _dual_hybrid_cost(inst, ring, k, g, p, l, b):
    """Of the k coordinates a share is enumerated, and the rest go through an ideal quantiser into one FFT [MATZOV22]."""
    n, lq, c1, l1, c2, l2 = inst
    noise = 4.0 ** -_tail(n - k, lq, c1 - k, l, c2, l2, b)[0] * 4 / 3
    out = {}
    for name, share in (("enumerate", 1), ("fft 1/3", 2 / 3), ("fft 1/2", 1 / 2), ("fft 2/3", 1 / 3), ("fft 5/6", 1 / 6), ("fft", 0)):
        kf = np.maximum(k * (1 - share), 1e-9)
        fft = np.maximum(C_SIEVE * b - share * g - 2, 0) * (share < 1)
        quant = kf * 4.0 ** l1 / (2 * pi * E) * 4.0 ** -np.minimum(fft / kf, 400)
        need = 4 * pi ** 2 * (noise + quant) / LN2 + np.log2(1 + (share * g + fft) * LN2)
        sieve, fail = C_SIEVE * b + np.maximum(0, need - SIEVE_OUT * b), share * p
        if share < 1 and not np.all(l == l1):
            sieve = np.where(l >= l1, sieve, np.inf)  # a lighter remainder must be paid for in full
        out[name] = np.logaddexp2(sieve + np.maximum(0, fail - log2(ring)), share * g + np.logaddexp2(need, fft) + fail)
    return out


def _optimise(cost, inst, dist, count, ring, top):
    """Minimise over guessed coordinates and block size on a grid that closes in on its best point."""
    kmax = max(0, min(inst[0], inst[2]) - 2)
    (k0, k1), (b0, b1), best = (0, kmax), (MIN_BETA, top + 10), {"bits": inf}
    if not dist.pmf or max(dist.pmf) < 0.6:
        k1 = kmax = min(kmax, top)
    for stage in range(4):
        ks = np.unique(np.round(k0 + (k1 - k0) * np.linspace(0, 1, 11 if stage else 19) ** (1 if stage else 2)))
        bs = np.unique(np.round(np.linspace(b0, b1, 21 if stage else 41)))
        opts = _guesses(dist, count, ks)
        keep = (opts[1] / 2 + opts[2] <= C_SIEVE * top + 20)[:, 0]
        k, g, p, l = (x[keep] for x in opts)
        for name, c in cost(inst, ring, k, g, p, l, bs[None, :]).items():
            i, j = np.unravel_index(c.argmin(), c.shape)
            if c[i, j] < best["bits"]:
                best = {"bits": float(c[i, j]), "beta": int(bs[j]), "guessed": int(k[i, 0]), "method": name}
        if best["bits"] == inf or (len(ks) > k1 - k0 and len(bs) > b1 - b0):
            break
        dk, db = max(5, (k1 - k0) // 6), max(10, (b1 - b0) // 6)
        k0, k1 = max(0, best["guessed"] - dk), min(kmax, best["guessed"] + dk)
        b0, b1 = max(MIN_BETA, best["beta"] - db), best["beta"] + db
    return best


# ---------------------------------------------------------------- algebraic and combinatorial attacks on LWE

def _factor(degree, count, top):
    """Coefficients of (1 - y)^count, y = z^degree, up to z^top."""
    out, c = [], 1
    while len(out) * degree <= top and c:
        out.append(c)
        c = -c * (count - len(out) + 1) // len(out)
    return out


@lru_cache(4096)
def _monomials(n, support):
    """Monomials of each degree with every exponent below 'support', until there are 2^230 of them."""
    top = 1
    while top < 256 and log2(comb(n + top, top) if support > top or 2 * top > n else comb(n, top)) < 230:
        top += 1
    free = [comb(n - 1 + i, i) for i in range(top + 1)]
    if support > top:
        return free
    f = _factor(support, n, top)
    return [sum(c * free[i - j * support] for j, c in enumerate(f[:i // support + 1])) for i in range(top + 1)]


def _groebner(n, m, degree, support):
    """Cost and degree of regularity for m semi-regular equations of the given degree [ACFP14]."""
    series = _monomials(n, support)
    if degree < len(series):
        f = _factor(degree, m, len(series) - 1)
        for i in range(degree, len(series)):
            if sum(c * series[i - j * degree] for j, c in enumerate(f[:i // degree + 1])) <= 0:
                return OMEGA * log2(sum(series[:i + 1])), i
    return inf, None


def _arora_ge(n, q, secret, error, m):
    cuts = [(error.support, m, 0.0)] if error.support <= 256 else []  # (degree, samples used, log2 repetitions)
    if error.pmf:  # bet that every error used lies among the likeliest values
        pm = sorted(error.pmf, reverse=True)
        for d in range(1, min(len(pm), 60)):
            out = sum(pm[d:])
            if out > 0:
                per = out / LN2 if out < 1e-9 else -log2(1 - out)
                for used in {min(m, int(x / per)) for x in (1, 8, 32, 96)}:
                    cuts.append((d, used, used * per))
    best = {"bits": inf}
    for d, used, reps in cuts:
        for k in (0, 2, 4, 8, 16, 32, 64, 128):
            fixed = reps + k * secret.entropy
            if k >= n or used < 1 or fixed >= min(best["bits"], 300):
                break
            bits, reg = _groebner(n - k, used, d, secret.support)
            if fixed + bits < best["bits"]:
                best = {"bits": fixed + bits, "degree": d, "regularity": reg, "guessed": k, "log2_samples": log2(used)}
    return best


def _bkw_reach(size, lq, rate2, s_sigma):
    """Most coordinates that coded BKW removes with lists of 2^size."""
    # The variance, over q^2, that the last FFT can bear.
    budget = (size - log2(size)) * LN2 / (4 * pi ** 2)
    top, best = min(400, floor(log2(size) - rate2)), 0.0
    while top >= 0 and budget <= 2.0 ** (top + rate2):
        top -= 1
    for t in range(max(0, top - 3), top + 1):
        spare = budget - 2.0 ** (t + rate2)
        if spare <= 0:
            continue
        gain = np.arange(t + 1) + 2 * log2(s_sigma) - log2(2 * pi * E)  # entry 0 is the FFT, entry i the i-th last step
        # At the optimum, a coordinate quantised with r bits adds a variance of 2^level / (1 + r ln 4).
        high, reach = log2(spare) + 8, 0.0
        for width in (32, 2, 1 / 8):  # close in on the highest level that fits the budget
            level = high - width / 16 * np.arange(1, 17)[:, None]
            bits = np.clip((gain - level) / 2, 0.5, lq)
            for _ in range(3):
                bits = np.clip((gain - level + np.log2(1 + 2 * LN2 * bits)) / 2, 0.5, lq)
            fits = np.where(bits < lq, size / bits * 2.0 ** np.minimum(gain - 2 * bits - log2(spare), 60), 0).sum(1) <= 1
            if fits.any():
                i = int(fits.argmax())
                high, reach = level[i, 0] + width / 16, (size / bits[i]).sum()
        best = max(best, reach)
    return best


def _sums(m, w):
    """log2 of the number of signed sums of w out of m samples."""
    return w * log2(2 * m) - lgamma(w + 1) / LN2 if m > 10 ** 6 else w + (lgamma(m + 1) - lgamma(w + 1) - lgamma(m - w + 1)) / LN2


def _bkw(n, q, secret, error, m):
    """Coded BKW in closed form, modulo q or a small divisor of it."""
    best = {"bits": inf}
    divisors = [d for d in list(range(2, 17)) + [2 ** i for i in range(5, 13)] if d < q and q % d == 0]
    for mod in [q] + divisors:
        rate2 = 2 * (log2(error.sigma) - log2(mod))
        if rate2 > -12:
            bias = _fourier(error, mod) if rate2 < 40 else 0
            if bias < 1e-6:
                continue
            rate2 = log2(max(1e-30, -log(bias)) / (2 * pi ** 2))
        lq, overhead = log2(mod), log2(n * log2(mod) * max(1, -rate2))

        def ok(size):
            plans = []
            if m > 1:  # make the list from signed sums of w samples
                w = _least(lambda w: _sums(m, w) >= size, 1, min(size, 2 * m // 3))
                plans.append(log2(w) if w else log2(m / (2 * pi * E)) + 2 * size / m)
            return any(_bkw_reach(size, lq, rate2 + a, secret.sigma) >= n for a in plans)
        size = _least(ok, 8, int(min(450, best["bits"] - overhead)))
        if size:
            best = {"bits": size + overhead, "log2_list": size, "modulus": mod}
    return best


def _search(n, q, secret, error):
    """Meet in the middle on the secret; for binary and ternary secrets, a rough allowance for representations."""
    h = log2(comb(n, secret.weight)) + secret.weight * (secret.support - 2) if secret.kind == "sparse" and \
        secret.weight <= n else n * secret.entropy
    power = 0.3 + 0.2 * min(1, error.entropy / log2(q)) if secret.support <= 3 else 0.5
    return {"bits": power * h + log2(n * log2(q)), "entropy": float(h)}


# ---------------------------------------------------------------- LWE

def lwe(n, q, secret, error, m, ring_degree=1):
    """LWE with n unknowns and m scalar samples (m may be math.inf). A plain number stands for gauss(number)."""
    n, q, m = int(n), int(round(q)), int(min(m, _MANY))
    if n < 1 or m < 1 or q < 2:
        raise ValueError("need n >= 1, m >= 1 and q >= 2 (q is the modulus, not its logarithm)")
    s, err, lq = _resolve(secret, n, q), _resolve(error, m, q), log2(q)
    (a, c1), (b, c2) = sorted([(s, n), (err, min(m, 10 ** 7))], key=lambda x: x[0].sigma)
    inst = (n, lq, c1, log2(a.sigma), c2 * (b.kind != "modq"), log2(b.sigma))
    found = _primal(*inst)
    beta, d = found or (n + min(m, 10 ** 6),) * 2
    est = Estimate(f"LWE(n={n}, q=2^{lq:.1f}, m=2^{log2(m):.1f})", beta)
    est.lattice["primal"] = {"bits": C_SIEVE * beta, "beta": beta, "d": d}
    if not found:
        est.warnings.append("the samples do not single out the secret, so the block size is the whole dimension")
    if found:
        est.lattice["dual"] = _dual(inst, beta)
        for name, cost in (("primal_hybrid", _primal_hybrid_cost), ("dual_hybrid", _dual_hybrid_cost)):
            est.lattice[name] = _optimise(cost, inst, a, c1, ring_degree, beta)
    est.other["arora_ge"] = _arora_ge(n, q, s, err, m)
    views = [(s, m)] + [(err, m - n)] * (m > n and err.sigma < s.sigma)  # n errors can stand in for the secret
    cheapest = lambda xs: min(xs, key=lambda x: x["bits"])
    informative = m * (lq - err.entropy) > n * s.entropy - 64
    est.other["bkw"] = cheapest([_bkw(n, q, x, err, mm) for x, mm in views]) if informative else {"bits": inf}
    est.other["search"] = cheapest([_search(n, q, x, err) for x, _ in views])
    return est


def mlwe(degree, rank, q, secret, error, samples):
    """Module LWE in a ring whose degree is a power of two; 'samples' counts ring elements."""
    return lwe(degree * rank, q, secret, error, degree * samples, ring_degree=degree)


# ---------------------------------------------------------------- validation against published figures, quoted in lattice.md

def _validate():
    rows = [(f"Kyber-{256 * k}", reference(c), b) for k, c, b in ((2, 1, 406), (3, 3, 626), (4, 5, 878))]
    rows += [(f"Dilithium-{c} MLWE", mlwe(256, l, 8380417, uniform(eta), uniform(eta), k), b)
             for c, k, l, eta, b in ((2, 4, 4, 2, 423), (3, 6, 5, 4, 624), (5, 8, 7, 2, 863))]
    assert all(abs(e.beta - b) <= 4 for _, e, b in rows)
    print("| Instance | Block size | Published |\n|-|-|-|")
    for name, e, b in rows:
        print(f"| {name} | {e.beta} | {b} |")
    below = [x - reference(c).lattice["dual_hybrid"]["bits"] for c, x in ((1, 115.4), (3, 173.7), (5, 241.8))]  # 2022/656, Table 2, C0
    print(f"\n> it comes out {min(below):.0f} to {max(below):.0f} bits below")
    print(f"> our count gives {lwe(64, 7681, UNIFORM, uniform(3), 2 ** 50).other['arora_ge']['bits']:.1f} bits")


if __name__ == "__main__":
    _validate()
