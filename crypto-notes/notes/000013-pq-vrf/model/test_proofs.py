#!/usr/bin/env python3
"""Checks of the calculator against brute force and simulation. Lines that begin with > are quoted in proofs.md."""
import itertools
import json
import math
import random
from pathlib import Path

import voleith

random.seed(1)


def siblings(leaves, chosen):
    """Nodes sent for these leaves of a heap-numbered tree."""
    seen = set()
    for i in chosen:
        i += leaves
        while i > 1 and i not in seen:
            seen.add(i)
            i >>= 1
    return sum(i ^ 1 not in seen for i in seen)


for n, k in ((11, 3), (13, 4), (22, 3)):
    sizes = [siblings(n, c) for c in itertools.combinations(range(n), k)]
    for t in set(sizes):
        assert math.isclose(voleith.open_probability(n, k, t), sum(s <= t for s in sizes) / len(sizes))
assert voleith.open_probability(11, 3, -1) == 0

# FAEST hides one leaf of each interleaved vector; the model hides a uniform subset.
for tau, w, t_open in voleith.PRESETS[128].values():
    k, big = divmod(128 - w, tau)
    leaves, trials, hits = (tau + big) << k, 100000, 0
    for _ in range(trials):
        js = [random.getrandbits(k + (i < big)) for i in range(tau)]
        hits += siblings(leaves, [tau * j + i if j < 1 << k else (tau << k) + big * (j - (1 << k)) + i
                                  for i, j in enumerate(js)]) <= t_open
    model = voleith.open_probability(leaves, tau, t_open)
    print(f"tau={tau}: a challenge opens with probability {hits / trials:.4f} simulated, {model:.4f} modelled")
    assert abs(hits / trials / model - 1) < 0.15

for name, p, published, _, source in voleith.validation():
    assert p.bytes == published or "1085" in source, name
for bits, d, q, preset, level in itertools.product((128, 5000), (1, 2, 3, 5, 17), (2, 3, 2 ** 61 - 1),
                                                   ("small", "fast"), (1, 3, 5)):
    p = voleith.best(bits, d, q, preset, level)
    assert p.soundness_bits >= voleith.LAMBDA[level] - voleith.SLACK - 1e-6

V, quote = voleith, lambda text: print(">", text)
for preset, per_bit, per_degree, word in (("small", 1.375, 176, ""), ("fast", 2, 256, "at most ")):
    rest = {V.voleith(w, d, preset=preset).bytes - per_bit * w - per_degree * (d - 2) for w in range(64, 10000, 104) for d in (2, 3)}
    assert word or len(rest) == 1
    quote(f"{word}{max(rest):,.0f} B, plus {per_bit} B per witness bit, plus {per_degree} B per degree above 2")
extra = [V.voleith(1024, d).bytes - 176 * d for d in (3, 6, 12, 24, 48)]
quote(f"costs about {min(b - a for a, b in zip(extra, extra[1:]))} B more")
extra = [V.voleith(1024, d, preset="fast").bytes - 256 * d for d in (3, 6, 12, 24, 48)]
quote(f"and {min(b - a for a, b in zip(extra, extra[1:]))} B or more at")
quote(f"({V.tcith(160, 2).bytes:,} B against {V.voleith(160, 2).bytes:,} B at 160 bits)")
for preset in ("small", "fast"):
    quote("({leaves:,} and {grinding_hashes:,})".format(**V._faest(preset, 128).counts))
plain, aes3, shake = (V.best(1024, 3, leaf=leaf) for leaf in ("aes2", "aes3", "shake"))
assert shake.bytes == plain.bytes and round(shake.prove_ms / plain.prove_ms) == 4
quote(f"({aes3.bytes - plain.bytes} B more at")
T, c = json.loads(Path(__file__).with_name("timings.json").read_text())["ns"], V._faest("small", 128).counts
block = (T["vole_leaf_16384bit"] - T["vole_leaf_2048bit"]) / 112
rule = 2 * c["leaves"] * (T["vole_leaf_2048bit"] + block * (math.ceil(c["rows"] / 128) - 16)) / 1e6
quote(f"gives {rule:.1f} ms for FAEST-128s against {V.faest_ms():.1f} ms here")
quote("2^%.1f tries at T = 102 and 2^%.1f at T = 99" % tuple(-math.log2(V.open_probability(22528, 11, t)) for t in (102, 99)))
# FAEST v3 at 128 bits: witness bits, tau, T_open, bytes of a leaf commitment, size.
for bits, tau, t_open, leaf, size in ((960, 11, 102, 48, 4066), (960, 17, 108, 48, 5170), (640, 11, 103, 32, 3466), (640, 17, 105, 32, 4170)):
    parts = V.voleith(bits, 7, tau=tau, t_open=t_open, leaf={48: "aes3", 32: "aes2"}[leaf]).parts
    assert parts["seeds"] + parts["leaf_commitments"] + parts["witness"] + (7 + 3) * 55 + 36 == size
print("all checks passed")
