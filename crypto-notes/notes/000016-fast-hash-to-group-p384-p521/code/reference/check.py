"""Checks the reference: the forms against each other, the inverses, RFC 9380's vectors, the generated files,
and every input on small curves.    check.py [full]"""
import collections
import itertools
import random
import sys
from pathlib import Path

import baselines
import cases
import constants
import derive
import edges
import fourth_root
import isogeny
import make_vectors
import maps
from curves import P384, P521, small_curves

HERE = Path(__file__).resolve().parent
FULL = sys.argv[1:] == ["full"]
SMALL = [(7, 1, 5), (7, 6, 11), (47, 15, 41), (47, 20, 47), (79, 3, 83), (79, 24, 83)]
rng = random.Random(1)
if not __debug__:
    sys.exit("the checks are assertions: run without -O")


def derive_forms(E, s, t):
    P = derive.form_b(E, s, t)
    assert P is not None and P == derive.form_a(E, s, t) == derive.form_ac(E, s, t) == derive.form_c(E, s, t) == derive.form_c_gcd(E, s, t)
    assert P[0] == derive.form_d(E, s, t)
    return P


def fourth_root_forms(E, u, v):
    P, Q = fourth_root.written(E, u, v), fourth_root.almost(E, u, v)
    assert P == fourth_root.shared(E, u, v) == fourth_root.forward(E, u, v)
    assert Q == fourth_root.inverse_in_power(E, u, v)
    return P, Q


def sixth_root_forms(E, t, u):
    P, Q = baselines.sixth_root_sum(E, t, u), baselines.sixth_root_almost(E, t, u)
    assert P == baselines.sixth_root(E, t, u) and Q == baselines.sixth_root_inverse_in_power(E, t, u)
    return P, Q


def refuses(f, *arguments):
    try:
        f(*arguments)
    except AssertionError:
        return True


def standard_curve(E):
    p, count = E.p, 300 if FULL else 10
    assert all(refuses(E.affine, *P) for P in [(0, 0, 0), (1, 1, 0), (1, 0, 0), (0, 1, 1), (0, p - 1, 1), (E.X1, 1, 1), (E.X1, 2**99, 1), (1, 0, 1)])
    assert refuses(E.affine, 5, edges.first(lambda k: E.sqrt(-k)[1] if E.is_square(-k) else None), 1)      # y^2 near p
    assert refuses(E.elements, bytes(E.L + 1)) and refuses(baselines.wide_elements, E, bytes(E.L))
    Q = None                                          # n P0 is the identity
    for bit in bin(E.n)[2:]:
        Q = E.add(E.add(Q, Q), derive.form_b(E, 0, 0) if bit == "1" else None)
    assert Q is None
    assert E.g(E.X0) == E.ETA**3 % p and E.g(E.X1) == -E.ETA**3 % p
    near = [0, 1, 2, p - 1, p - 2, (p - 1) // 2, (p + 1) // 2]
    pairs = [*itertools.product(near, near), *((rng.randrange(p), rng.randrange(p)) for _ in range(count))]
    padding = set()
    for u, v in pairs + [pair for _, pair in edges.fourth_root_poles(E)]:
        P = derive_forms(E, u, v)
        data = derive.invert(E, P, 256, rng)
        assert derive.derive(E, data) == P
        padding |= {data[0] >> p.bit_length() % 8, data[E.L] >> p.bit_length() % 8}
        P, _ = fourth_root_forms(E, u, v)
        assert fourth_root.written(E, *E.elements(fourth_root.invert(E, P, 512, rng))) == P
    assert derive.invert(E, None, 256, rng) is None
    for invert in (derive.invert, fourth_root.invert):    # k tries, no more and no fewer
        assert invert(E, P, 0, rng) is None
        assert 30 < sum(invert(E, P, 1, rng) is None for _ in range(100)) < 70
    assert len(padding) > 64                          # the inverse fills the top bits
    for kind in ("RO", "NU"):
        assert len(list(cases.rfc9380_inputs(E, kind))) == 17
    for u in edges.sswu_exceptions(E):                # section 6.6.2: x = B / (Z A), which is on the curve
        x, y = baselines.sswu(E, u)
        assert x == E.div(E.b, -3 * baselines.sswu_z(E)) and y & 1 == u & 1
    kinds = set()
    for u0, u1 in edges.sswu_coincidences(E):
        assert baselines.sswu_twice_almost(E, u0, u1) is None
        kinds.add(tuple(a == b for a in baselines.sswu_candidates(E, u0) for b in baselines.sswu_candidates(E, u1)))
    assert {kind.index(True) for kind in kinds if sum(kind) == 1} == {0, 1, 2, 3}
    if E is P384:
        collisions = [sixth_root_forms(E, t, u) for t, u in edges.sixth_root_collisions(E)]
        assert all(Q is None for _, Q in collisions) and sum(P is None for P, _ in collisions) in range(2, 5)
        for t, u in pairs:
            sixth_root_forms(E, t, u)
    else:
        points = [baselines.swiftec(E, u, t, 0) for u, t in pairs]
        assert all(baselines.swiftec(E, u, t, 1) == E.neg(P) for (u, t), P in zip(pairs, points)) and None not in points
        assert sum(baselines.swiftec(E, u, t, 0) is None for u, t in edges.swiftec_poles(E)) >= 8
    print(E.name, len(pairs), "pairs: the forms agree, the inverses invert")


def small_derive(E):
    """The number of preimages of each point, the inverse, and the restrictions to lines."""
    p, field = E.p, range(E.p)
    image = {(s, t): derive_forms(E, s, t) for s in field for t in field}
    preimages = collections.defaultdict(set)
    for pair, P in image.items():
        preimages[P].add(pair)
    assert len(preimages) == E.n - 1
    bad, B = (p - 1) // 2 + p + 1 - E.n, image[0, 0]
    assert bad == sum(not E.is_square(E.g(E.X0 - E.ETA * s * s)) for s in field)
    for P, found in preimages.items():
        tries = [pair for c in (0, 1) for z in field if (pair := derive.attempt(E, P, c, z))]
        missed = {(s, 0) for s in field if not E.is_square(E.g(E.X0 - E.ETA * s * s))} if P == B else set()
        assert len(tries) == len(set(tries)) and set(tries) == found - missed and missed <= found
        sources = (E.div(P[0] - E.X0, E.ETA), E.div(E.ETA, E.X1 - P[0]))
        least = sum(bad if W and E.is_square(W) else (p - 1) // 2 for W in sources)
        assert least <= len(tries) <= least + sum(not (W and E.is_square(W)) for W in sources)
    for k in field:
        for line in ([(k, h) for h in field], [(h, k) for h in field], [(h, h + k) for h in field]):
            hits = collections.Counter(image[derive.mix(E, *pair)] for pair in line)
            assert all(n <= (3 if P == B else 2) for P, n in hits.items())


def small_inverse(E):
    """The inverse reaches every preimage of a point other than B."""
    P = derive.form_b(E, 5, 6)
    found = {tuple(E.elements(derive.invert(E, P, 256, rng))) for _ in range(20 * E.p)}
    assert found == {h for h in itertools.product(range(E.p), repeat=2) if derive.form_b(E, *derive.mix(E, *h)) == P}


def small_fourth_root(E):
    p, field = E.p, range(E.p)
    image = {(u, v): fourth_root_forms(E, u, v) for u in field for v in field}
    preimages = collections.defaultdict(set)
    for (u, v), (P, _) in image.items():
        if v:
            preimages[P].add((u, v))
    for P, found in preimages.items():
        tries = [pair for s in field for bit in (0, 1) if (pair := fourth_root.attempt(E, P, s, bit))]
        assert len(tries) == len(set(tries)) and set(tries) == found
        assert {tuple(E.elements(fourth_root.invert(E, P, 512, rng))) for _ in range(3)} <= found
    assert {tuple(E.elements(fourth_root.invert(E, P, 512, rng))) for _ in range(20 * p)} == found     # for the last point
    return sum(P != Q for P, Q in image.values()) / p


def small_sixth_root(E):
    return sum(P != Q for P, Q in (sixth_root_forms(E, t, u) for t in range(E.p) for u in range(E.p))) / E.p


def small_sswu(E):
    pairs = itertools.product(range(E.p), repeat=2)
    return sum(baselines.sswu_twice(E, *pair) != baselines.sswu_twice_almost(E, *pair) for pair in pairs) / E.p


def small_rules(E):
    """roots and the rule for Z, against searches through the field."""
    field, Z = range(E.p), baselines.sswu_z(E)
    for f in ([E.b, -3, 0, 1], [-E.b, 0, 1], [6, 11, 6, 1], [0, 0, 2, 0, 0, -2], [3, 5], [1]):
        assert isogeny.roots(f, E.p) == [x for x in field if sum(a * x**i for i, a in enumerate(f)) % E.p == 0]
    fit = lambda Z: not E.is_square(Z) and all(E.g(x) != Z % E.p for x in field) and E.is_square(E.g(E.div(E.b, -3 * Z)))
    assert fit(Z) and not any(fit(k) for k in range(1 - abs(Z), abs(Z)) if k not in (-1, 0)) and (Z > 0 or not fit(-Z))


def edge_cases(E):
    """Each kind of special input is among the cases for code/c."""
    table = maps.table(E)
    for name, (length, f) in table.items():
        data = list(cases.inputs(E, name, length, 3, random.Random(0)))
        assert {len(d) for d in data} == {length} and len(set(data)) > 100
        if name in ("sswu_hash", "total_twice", "fourth_root_written", "sixth_root", "swiftec", "two_symbols"):
            assert any(not any(f(d)) for d in data[-150:])
    data = rng.randbytes(4 * E.L)
    assert table["derive_b_x2"][1](data) == table["derive_b"][1](data[:2 * E.L]) + table["derive_b"][1](data[2 * E.L:])
    assert table["derive_d"][1](data[:2 * E.L]) == table["derive_b"][1](data[:2 * E.L])[:E.L]


assert all(pow(2, E.p, E.p) == 2 for E in (P384, P521))   # the searches below end only modulo a prime
assert [(E.p, E.b, E.n) for E in small_curves([7, 47, 79], 2)] == SMALL
for E in small_curves(*(([47, 71, 79, 103, 127, 191, 223, 239], 2) if FULL else ([47, 79], 1))):
    small_derive(E)
    small_inverse(E)
    assert len({baselines.two_symbols(E, m, s) for m in range(E.p) for s in range(E.p)}) == E.n
    line = f"{E.name}, order {E.n}: all inputs"
    if E.p % 16 == 15:
        line += f"; fourth root, inversion in the power: another point on {small_fourth_root(E):.1f} p"
    if E.p % 12 == 11:
        line += f"; sixth root: on {small_sixth_root(E):.1f} p"
    print(line + f"; simplified SWU twice: on {small_sswu(E):.1f} p", flush=True)
for E in small_curves([47, 71, 79, 103], 4):
    small_rules(E)
make_vectors.check()
assert (HERE.parent / "c/constants.h").read_text() == constants.header() + "\n"
for E in (P384, P521):
    standard_curve(E)
    edge_cases(E)
print("PASS")
