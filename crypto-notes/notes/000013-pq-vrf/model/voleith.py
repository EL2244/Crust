#!/usr/bin/env python3
"""Sizes and work of VOLE-in-the-head and TCitH (GGM) proofs. See proofs.md.

    import sys; sys.path.insert(0, "model")
    from voleith import voleith, tcith, best, optimise, curve
    p = voleith(960, degree=3, preset="small")   # or "fast"; level=1, 3 or 5
    p.bytes, p.prove_ms, p.verify_ms, p.work, p.counts, p.parts, p.params
    best(960, 3)                     # the smaller of voleith() and tcith()
    optimise(960, 3, budget=20)      # fewest bytes within 20 ms; or budget="small"/"fast"
    curve(960, 3)                    # bytes against prover time

    python3 voleith.py WITNESS_BITS [DEGREE [FIELD]]      python3 voleith.py validate

witness_bits  all committed values; for a field of q elements, (elements) * log2(q).
degree        the largest total degree of a constraint. Their number costs no bytes.
field         the size q of the field in which the witness lives.
mults         big-field products that the verifier needs to evaluate the constraints, if
              they are much denser than those of AES. It changes time only.
leaf          "aes2" (2*lambda bits, as FAEST-EM; default), "aes3" (FAEST) or "shake".

A preset fixes the work on trees and grinding at that of FAEST-s or FAEST-f. Expanding the
leaves still grows with the witness; p.work is total prover work over FAEST-128s's.
Times are estimates for the machine of ePrint 2026/164 (FAEST-128s signs in 3.9 ms).
"""
import math
import sys
from dataclasses import dataclass
from functools import lru_cache

import numpy as np

LAMBDA = {1: 128, 3: 192, 5: 256, 128: 128, 192: 192, 256: 256}
B_PAD = 16
# FAEST accepts a soundness error of 3/2^lambda per hash query (2026/164, Theorem 38).
# That allowance is the default here. slack=0 gives the rule of SDitH and MQOM.
SLACK = math.log2(3)
# (tau, grinding bits, T_open): 2026/164, Table 4.
PRESETS = {128: {"small": (11, 7, 102), "fast": (16, 8, 110)},
           192: {"small": (16, 12, 162), "fast": (24, 8, 163)},
           256: {"small": (22, 6, 245), "fast": (32, 8, 246)}}
FAEST_WITNESS = {128: 1280, 192: 2496, 256: 3104}
LEAF_BLOCKS = {"aes2": 2, "aes3": 3, "shake": 2}
# Nanoseconds, fitted to Tables 4 and 5 of 2026/164. A leaf includes its share of the tree,
# its commitment and the hash of that. A row is one bit of VOLE after the leaves are summed.
NS = {128: dict(aes2=68, aes3=99, shake=372, block=2.1, row=38, trial=65, mult=3),
      192: dict(aes2=140, aes3=197, shake=290, block=3.5, row=115, trial=65, mult=6),
      256: dict(aes2=174, aes3=244, shake=297, block=3.9, row=105, trial=65, mult=9)}
EPS = 1e-9


@dataclass
class Proof:
    system: str
    bytes: int
    prove_ms: float
    verify_ms: float
    soundness_bits: float   # -log2 of the cheating probability per hash query
    params: dict
    parts: dict             # bytes by component
    counts: dict            # leaves, 128-bit PRG blocks, VOLE rows, grinding hashes, products

    @property
    def work(self):
        """Prover work as a multiple of FAEST-128s's."""
        return self.prove_ms / faest_ms("small")

    def __getitem__(self, key):
        return getattr(self, key)

    def __int__(self):
        return self.bytes

    def __repr__(self):
        ps = " ".join(f"{k}={v}" for k, v in self.params.items())
        return (f"<{self.system} {self.bytes} B, prove {self.prove_ms:.2f} ms, verify "
                f"{self.verify_ms:.2f} ms, {self.soundness_bits:.1f} bits; {ps}>")


def _ceil(x):
    return math.ceil(x - EPS)


# ---- opening all but tau leaves of one GGM tree ----

@lru_cache(None)
def _open_pmf(n, k):
    """Distribution of the number of seeds sent to hide k random leaves of a complete
    binary tree with n leaves. Exact for a uniform k-subset."""
    if k == 0:
        return np.array([0.0, 1.0])
    if n == 1:
        return np.array([1.0])
    full = 1 << (n - 1).bit_length()
    left = min(full // 2, n - full // 4)
    right = n - left
    total = math.comb(n, k)
    terms = [np.convolve(_open_pmf(left, j), _open_pmf(right, k - j))
             * (math.comb(left, j) * math.comb(right, k - j) / total)
             for j in range(max(0, k - right), min(k, left) + 1)]
    out = np.zeros(max(map(len, terms)))
    for t in terms:
        out[:len(t)] += t
    return out


@lru_cache(None)
def _open_cdf(leaves, tau):
    return np.cumsum(_open_pmf(leaves, tau))


def open_probability(leaves, tau, t_open):
    """Probability that a challenge can be opened with at most t_open seeds."""
    cdf = _open_cdf(leaves, tau)
    return float(cdf[min(t_open, len(cdf) - 1)]) if t_open >= 0 else 0.0


def smallest_t_open(leaves, tau, probability):
    """The least T_open that a challenge meets with at least this probability."""
    cdf = _open_cdf(leaves, tau)
    return min(int(np.searchsorted(cdf, probability * (1 - EPS))), len(cdf) - 1)


# ---- sizes at given parameters ----

def _whole(bits, unit):
    return _ceil(bits / unit) * unit


def _vole_layout(blocks, lam, slack):
    """Bits per repetition: witness, masks of the constraint polynomial, consistency check."""
    wit = mask = check = 0
    for bits, d, q in blocks:
        lq, binary = math.log2(q), q & (q - 1) == 0
        wit += bits
        mask += (d - 1) * _whole(lam if binary else lam - slack, lq)
        check += lam + B_PAD if binary else _whole(lam + B_PAD, lq)
    return wit, mask, check


def _tcith_layout(blocks, lam, slack, log_n):
    wit = mask = 0
    for bits, d, q in blocks:
        wit += bits
        point = _whole(log_n, math.log2(q))     # the field must hold N evaluation points
        mask += (d - 1) * _whole(lam - slack, point)
    return wit, mask, 0


def _leaves(depth, tau):
    """Leaves when 'depth' challenge bits are spread over tau repetitions, as FAEST does."""
    k, big = divmod(depth, tau)
    return (tau + big) << k


def _layout(system, blocks, lam, slack, tau, depth):
    if system == "voleith":
        return _vole_layout(blocks, lam, slack)
    return _tcith_layout(blocks, lam, slack, -(-depth // tau))


def _loss(system, blocks, tau):
    d = max(b[1] for b in blocks)
    return math.log2(d) * (1 if system == "voleith" else tau)


def _times(lam, leaf, leaves, rows, trials, mults, d):
    c = NS[lam]
    shared = leaves * (c[leaf] + c["block"] * _ceil(rows / 128))
    return ((shared + rows * c["row"] * (1 + d / 8) + trials * c["trial"]
             + mults * (d + 1) * c["mult"]) / 1e6,
            (shared + rows * c["row"] + mults * c["mult"]) / 1e6)


def _price(system, blocks, lam, tau, depth, grind, t_open, leaf="aes2", mults=0,
           slack=SLACK, tree="one", header_bits=None, point_bits=None):
    wit, mask, check = _layout(system, blocks, lam, slack, tau, tau * point_bits if point_bits else depth)
    rows, leaves = wit + mask + check, _leaves(depth, tau)
    if tree == "one":
        accept = open_probability(leaves, tau, t_open)
        if accept == 0:
            raise ValueError("no challenge can be opened with so few seeds")
    elif tree in ("separate", "correlated"):
        accept, t_open = 1.0, depth
        if tree == "correlated":
            wit = max(0, wit - lam)
    else:
        raise ValueError("tree is 'one', 'separate' or 'correlated'")
    trials = 2.0 ** grind / accept
    if header_bits is None:     # last challenge, salt, grinding counter
        header_bits = max(lam, depth) + 128 + max(32, _whole(math.log2(trials) + 7, 8))
    parts = dict(witness=tau * wit, masks=tau * mask, consistency=tau * check,
                 seeds=t_open * lam, leaf_commitments=tau * LEAF_BLOCKS[leaf] * lam,
                 header=header_bits)
    prove, verify = _times(lam, leaf, leaves, rows, trials, mults, max(b[1] for b in blocks))
    return Proof(system, _ceil(sum(parts.values()) / 8), prove, verify,
                 depth + grind - _loss(system, blocks, tau),
                 dict(tau=tau, log_n=round(depth / tau, 2), grind=grind, t_open=t_open,
                      tree=tree, leaf=leaf),
                 {k: v / 8 for k, v in parts.items()},
                 dict(leaves=leaves, prg_blocks=leaves * _ceil(rows / 128), rows=_ceil(rows),
                      grinding_hashes=round(trials), mults=mults))


def _blocks(witness_bits, degree, field):
    if witness_bits < 0 or degree < 1 or field < 2:
        raise ValueError("need witness_bits >= 0, degree >= 1 and field >= 2")
    return ((witness_bits, int(degree), int(field)),)


@lru_cache(None)
def _faest(preset, lam):
    tau, w, t_open = PRESETS[lam][preset]
    return _price("voleith", ((FAEST_WITNESS[lam], 3, 2),), lam, tau, lam - w, w, t_open, "aes3")


def faest_ms(preset="small", level=1):
    """The model's prover time for FAEST itself."""
    return _faest(preset, LAMBDA[level]).prove_ms


def _search(system, blocks, lam, budget_ms, trees_only, leaf="aes2", mults=0, slack=SLACK,
            tree="one", header_bits=None, verify_ms=None, max_leaves=None, max_trials=None):
    """Fewest bytes over tau, tree depth, grinding and T_open. With trees_only the limits
    are max_leaves and max_trials; otherwise the limit is total prover time."""
    d = max(b[1] for b in blocks)
    cap = max_trials if trees_only else budget_ms * 1e6 / NS[lam]["trial"]
    found, first = None, None
    for tau in range(2, 2 * lam + 1):
        if first and tau > first + max(3, first // 4):
            break
        need = _ceil(lam - slack + _loss(system, blocks, tau))
        for grind in range(int(math.log2(max(cap, 1)) + EPS) + 1):
            depth = need - grind
            if depth < tau or (system == "tcith" and 1 << (depth // tau) < d):
                continue
            leaves = _leaves(depth, tau)
            if leaves > (max_leaves or 2 ** 50):
                continue
            trials = cap
            if not trees_only:
                rows = sum(_layout(system, blocks, lam, slack, tau, depth))
                prove, verify = _times(lam, leaf, leaves, rows, 0, mults, d)
                trials = (budget_ms - prove) * 1e6 / NS[lam]["trial"]
                if trials < 2 ** grind or (verify_ms and verify > verify_ms):
                    continue
            t_open = smallest_t_open(leaves, tau, 2 ** grind / trials) if tree == "one" else 0
            p = _price(system, blocks, lam, tau, depth, grind, t_open, leaf, mults, slack,
                       tree, header_bits)
            first = first or tau
            if not found or (p.bytes, p.prove_ms) < (found.bytes, found.prove_ms):
                found = p
    return found


def _at_preset(system, blocks, lam, preset, **kw):
    ref = _faest(preset, lam).counts
    # FAEST-256 hardly grinds; every level may grind at least as much as level 1 does.
    trials = max(ref["grinding_hashes"], _faest(preset, 128).counts["grinding_hashes"]) + 1
    p = _search(system, blocks, lam, None, True, max_leaves=ref["leaves"], max_trials=trials, **kw)
    if not p:
        raise ValueError(f"{system} cannot reach this degree within the preset")
    return p


# ---- the interface ----

def voleith(witness_bits, degree=2, field=2, preset="small", level=1, *, tau=None, grind=None,
            t_open=None, leaf="aes2", mults=0, slack=SLACK, header_bits=None):
    """A VOLE-in-the-head proof laid out as in FAEST v2. Give a preset, or tau with optional
    grind (default 0) and t_open (default: the median); the tree depth then follows."""
    lam, blocks = LAMBDA[level], _blocks(witness_bits, degree, field)
    kw = dict(leaf=leaf, mults=mults, slack=slack, header_bits=header_bits)
    if tau is None:
        if grind is not None or t_open is not None:
            raise ValueError("grind and t_open need tau")
        return _at_preset("voleith", blocks, lam, preset, **kw)
    grind = grind or 0
    depth = max(tau, _ceil(lam - slack + _loss("voleith", blocks, tau)) - grind)
    if t_open is None:
        t_open = smallest_t_open(_leaves(depth, tau), tau, 0.5)
    return _price("voleith", blocks, lam, tau, depth, grind, t_open, **kw)


def tcith(witness_bits, degree=2, field=2, preset="small", level=1, *, tau=None, grind=None,
          t_open=None, log_n=None, tree="one", leaf="aes2", mults=0, slack=SLACK,
          header_bits=None, point_bits=None):
    """A five-round TCitH proof with GGM trees: no consistency check, but each repetition
    has error degree/N. tree="correlated" is MQOM's; read the caveat in proofs.md first."""
    lam, blocks = LAMBDA[level], _blocks(witness_bits, degree, field)
    kw = dict(leaf=leaf, mults=mults, slack=slack, tree=tree, header_bits=header_bits)
    if tau is None:
        if grind is not None or t_open is not None or log_n is not None:
            raise ValueError("grind, t_open and log_n need tau")
        return _at_preset("tcith", blocks, lam, preset, **kw)
    grind = grind or 0
    need = _ceil(lam - slack + _loss("tcith", blocks, tau)) - grind
    depth = need if log_n is None else round(tau * log_n)
    if depth < need:
        raise ValueError(f"these parameters are {need - depth} bits short of the level")
    if t_open is None and tree == "one":
        t_open = smallest_t_open(_leaves(depth, tau), tau, 0.5)
    return _price("tcith", blocks, lam, tau, depth, grind, t_open, point_bits=point_bits, **kw)


def best(witness_bits, degree=2, field=2, preset="small", level=1, **kw):
    """The smaller of voleith() and tcith() at a preset."""
    out = [voleith(witness_bits, degree, field, preset, level, **kw)]
    try:
        out.append(tcith(witness_bits, degree, field, preset, level, **kw))
    except ValueError:
        pass
    return min(out, key=lambda p: p.bytes)


def size(*args, **kw):
    """best(...).bytes"""
    return best(*args, **kw).bytes


def optimise(witness_bits, degree=2, field=2, budget="small", level=1, *, system="best", **kw):
    """Fewest bytes with total prover time at most 'budget': milliseconds, or "small" or
    "fast" for FAEST's own total. verify_ms=... also caps the verifier. None if nothing fits."""
    lam, blocks = LAMBDA[level], _blocks(witness_bits, degree, field)
    ms = faest_ms(budget, level) if isinstance(budget, str) else budget
    out = [_search(s, blocks, lam, ms, False, **kw)
           for s in (("voleith", "tcith") if system == "best" else (system,))]
    return min(filter(None, out), key=lambda p: p.bytes, default=None)


optimize = optimise


def curve(witness_bits, degree=2, field=2, level=1,
          budgets=(0.25, 0.5, 1, 2, 4, 10, 30, 100, 1000), **kw):
    """[(budget in ms, Proof)] for the budgets that can be met."""
    out = [(b, optimise(witness_bits, degree, field, b, level, **kw)) for b in budgets]
    return [(b, p) for b, p in out if p]


def validation():
    """Rows (name, Proof, published bytes, published sign and verify ms or None, source)."""
    rows = []
    for name, lam, wit, leaf, sets in [
        ("FAEST-128", 128, 1280, "aes3", [(11, 7, 102, 4506, 3.878, 3.041), (16, 8, 110, 5924, .524, .432)]),
        ("FAEST-192", 192, 2496, "aes3", [(16, 12, 162, 11260, 15.038, 11.475), (24, 8, 163, 14948, 2.030, 1.759)]),
        ("FAEST-256", 256, 3104, "aes3", [(22, 6, 245, 20696, 24.716, 24.726), (32, 8, 246, 26548, 3.067, 2.901)]),
        ("FAEST-EM-128", 128, 960, "aes2", [(11, 7, 103, 3906, 2.809, 2.253), (16, 8, 112, 5060, .455, .337)]),
        ("FAEST-EM-192", 192, 1728, "aes2", [(16, 8, 162, 9340, 11.401, 10.576), (24, 8, 176, 12380, 1.467, 1.333)]),
        ("FAEST-EM-256", 256, 2688, "aes2", [(22, 6, 218, 17984, 17.537, 17.004), (32, 8, 234, 23476, 2.615, 2.431)]),
    ]:
        for v, (tau, w, t, pub, s, ver) in zip("sf", sets):
            rows.append((name + v, voleith(wit, 3, level=lam, tau=tau, grind=w, t_open=t, leaf=leaf),
                         pub, (s, ver), "2026/164 T5"))
    for lv, wit, sets in [(1, 616, [(11, 9, 107, 3705), (16, 2, 101, 4484)]),
                          (3, 880, [(16, 2, 157, 7964), (24, 2, 153, 9916)]),   # 876 bits, padded
                          (5, 1144, [(21, 6, 216, 14121), (32, 2, 207, 17540)])]:
        for v, (tau, w, t, pub) in zip(("short", "fast"), sets):
            rows.append((f"SDitH2-L{lv}-{v}",
                         voleith(wit, 4, level=lv, tau=tau, grind=w, t_open=t, slack=0,
                                 header_bits=4 * LAMBDA[lv] + 32), pub, None, "2026/1722 T9"))
    for lv, sets, fields in [
        (1, [(12, 11, 8), (17, 8, 9)], [(2, 160, 2820, 3144), (16, 224, 2916, 3280)]),
        (3, [(18, 11, 12), (27, 8, 3)], [(2, 240, 6280, 7414), (16, 336, 6496, 7738)]),
        (5, [(25, 11, 6), (36, 8, 4)], [(2, 320, 11564, 13124), (16, 464, 12014, 13772)]),
    ]:
        for q, wit, *pubs in fields:
            for v, (tau, log_n, w), pub in zip(("short", "fast"), sets, pubs):
                rows.append((f"MQOM2-L{lv}-gf{q}-{v}",
                             tcith(wit, 2, q, level=lv, tau=tau, log_n=log_n, grind=w, slack=0,
                                   tree="correlated", header_bits=5 * LAMBDA[lv] + 32,
                                   point_bits=_whole(log_n, 8)),
                             pub, None, "2026/1722 T9"))
    # The preset with no adjustment, against other authors' figures.
    for name, wit, d, q, pub, src in [
        ("FAESTER-128s", 1600, 2, 2, 4594, "2026/164 T5"),
        ("Kyber512 key", 512 * math.log2(3329), 7, 3329, 11754, "2025/1085 T4"),
        ("Dilithium2 key", 1024 * math.log2(8380417), 5, 8380417, 36241, "2025/1085 T4"),
        ("2^12 gates, 64-bit field", 4196 * 64, 2, 2 ** 64, 364500, "2025/1085 T3"),
    ]:
        rows.append((name, voleith(wit, d, q), pub, None, src))
    return rows


if __name__ == "__main__":
    a = sys.argv[1:]
    if a == ["validate"]:
        for name, p, pub, t, src in validation():
            times = f"  sign {p.prove_ms:.2f}/{t[0]}  verify {p.verify_ms:.2f}/{t[1]}" if t else ""
            print(f"{name:22} model {p.bytes:6} published {pub:6} error {p.bytes - pub:+d}  "
                  f"{p.soundness_bits:.1f} bits  {p.counts['grinding_hashes']} trials{times}")
    elif a:
        args = [float(a[0])] + [int(x) for x in a[1:3]]
        for preset in ("small", "fast"):
            p = best(*args, preset=preset)
            print(preset, p, p.parts)
        for b, p in curve(*args):
            print(f"{b:6} ms", p)
    else:
        print(__doc__)
