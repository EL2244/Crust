"""Classes of secret inputs for the tests of tools/ct: the cases of both maps, their degenerate lines, and bytes
solved for so that a symbol, an inversion or a power meets a special value."""
import functools
import math
import random
import sys
from pathlib import Path

import inputs

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "reference"))
import derive
import fourth_root
from curves import P384, P521
from isogeny import add, mul, roots


def divsteps(f, g):
    """The number of division steps until g is zero; d is twice the counter, which starts at 1/2."""
    n, d = 0, 1
    while g:
        f, g, d = (g, (g - f) // 2, 2 - d) if d > 0 and g & 1 else (f, (g + (g & 1) * f) // 2, 2 + d)
        n += 1
    return n


@functools.lru_cache(None)
def extreme(p, sign, width=48):
    """Values on which the division steps end late (sign 1) or early (-1).  The first k steps follow the low k bits, so
    these are chosen one at a time, keeping the choices under which f and g, weighted by the counter, stay long or short."""
    top = 5 << p.bit_length() - 3
    beam = [(0, 1, p, top, 0, 1)]                     # low bits, d, f, g, and what bit k adds to f and to g
    for k in range(p.bit_length() - 3):
        more = []
        for low, d, f, g, u, w in beam:
            for low, f, g in (low, f, g), (low + (1 << k), f + u, g + w):
                odd = g & 1
                more.append((low, 2 - d, g, (g - f) // 2, 2 * w, w - u) if d > 0 and odd else
                            (low, 2 + d, f, (g + odd * f) // 2, 2 * u, w + odd * u))
        beam = sorted(more, key=lambda m: -sign * math.hypot(m[2] * 2 ** (-m[1] / 4), m[3] * 2 ** (m[1] / 4)))[:width]
    return sorted((top + m[0] for m in beam), key=lambda v: -sign * divsteps(p, v))[:width // 2]


def patterns(p, r, names):
    return {k: f for k, f in inputs.patterns(p, r).items() if k in names.split()}


def elements(p, r):
    """Special values of the elements that a map reads."""
    return {"0": lambda: 0} | patterns(p, r, "1 -1 one-bit sparse dense high-half-zero")


def values(p, r):
    """Special arguments of a symbol, an inversion or a power."""
    return patterns(p, r, "1 -1 one-bit sparse dense words-equal") | {
        "small": lambda: r.randrange(1, 256), "slow": lambda: r.choice(extreme(p, 1)), "short": lambda: r.choice(extreme(p, -1))}


def until(test, draw):
    while not test(x := draw()):
        pass
    return x


@functools.lru_cache(None)
def solved(E, name, kind, count=8):
    """About count roots of f = v, for the polynomial f of this name and values v of this kind; none if there are none."""
    p, r = E.p, random.Random(f"{E.name} {name} {kind}")
    cube = lambda a: mul(mul(a, a, p), a, p)
    x, B, K = [E.X0, E.ETA], fourth_root.constants(E).B, fourth_root.constants(E).K
    g = add(add(cube(x), x, p, -3), [E.b], p)         # g(X0 + ETA W)
    q = add(cube([1, 14, 1]), mul([0, K, -K], cube([1, -1]), p), p)
    f, keep = {
        "first": (g, lambda W: not E.is_square(W)),   # W = -s^2
        "second": (g, E.is_square),                   # W = t^2
        "power": ([0, 0] + g, lambda W: E.is_square(W) or E.is_square(E.g(E.X0 + E.ETA * W))),  # form C
        "z": ([0, 0, 0, 1], lambda t: not E.is_square(E.g(E.X0 + E.ETA * t * t))),              # Z = t^3
        "fourth": ([0] + mul(q, q, p), bool),         # s q^2, without the factor B of q
        "written": ([0] + mul(mul(q, q, p), [B * B], p), bool)}[name]
    found = set()
    for v in dict.fromkeys(values(p, r)[kind]() for _ in range(6 * count)):
        found |= set(filter(keep, roots(add(f, [v], p, -1), p)))
        if len(found) >= count:
            break
    return sorted(found)


def pairs(E, op, r):
    """Classes of (s, t) for DERIVE."""
    p = E.p
    any = lambda: r.randrange(1, p)
    root = lambda a: E.sqrt(a)[1] * r.choice((1, -1)) % p
    square = lambda W: E.is_square(E.g(E.X0 + E.ETA * W))
    bad = lambda: until(lambda s: not square(-s * s), any)
    case = lambda s, t: ("s-x", "s-x1")[s & 1] if square(-s * s) else ("t-x1", "t-x")[square(t * t)]
    c = {f"case-{k}-{('even', 'odd')[odd]}": lambda k=(k, odd): until(lambda a: (case(*a), a[1] & 1) == k, lambda: (any(), any()))
         for k in ("s-x", "s-x1", "t-x", "t-x1") for odd in (0, 1)}
    for k, f in elements(p, r).items():
        c["s:" + k], c["t:" + k] = lambda f=f: (f(), any()), lambda f=f: (bad(), f())
    c |= {"t:0-any-s": lambda: (any(), 0), "s-t:0": lambda: (0, 0), "s-t:equal": lambda: (any(),) * 2, "s-t:opposite": lambda: (s := any(), p - s)}

    def gcd(v):                                       # form C': the argument is g(X0 - ETA s^2) s^2 t^2
        s = until(lambda s: square(-s * s) == E.is_square(v), any)
        return s, root(E.div(v, E.g(E.X0 - E.ETA * s * s) * s * s))
    solve = {"first": lambda W: (root(-W), any()), "second": lambda W: (bad(), root(W)), "z": lambda t: (bad(), t),
             "power": lambda W: (bad(), root(W)) if E.is_square(W) else (root(-W), any())}
    form = "gcd" if "gcd" in op else op.split("_")[1]
    targets = {"c": ["first", "power"], "entry": ["first", "power"], "ac": ["power"], "gcd": ["second"]}.get(form, ["first", "second"])
    steps = {"a": [], "ac": [], "gcd": [], "d": targets}.get(form, ["first"]) 
    inverts = ["z"] * (form in ("a", "b") and "affine" in op)
    for k, f in values(p, r).items():
        names = inverts + (steps if k in ("slow", "short") else targets)  # steps: what goes through a symbol
        if form == "gcd":
            c["gcd:" + k] = lambda f=f: gcd(f())
        c |= {f"{n}:{k}": lambda n=n, W=W: solve[n](r.choice(W)) for n in names if (W := solved(E, n, k))}
    return c


def fourth(E, op, r):
    """Classes of (u, v) for the fourth-root map."""
    p = E.p
    any = lambda: r.randrange(1, p)
    first = lambda u: E.g(E.X0 + E.ETA * u * u)

    def with_s(s):
        u = until(lambda u: E.is_square(first(u)) == E.is_square(s), any)
        return u, E.sqrt(E.div(s, first(u)))[1] * r.choice((1, -1)) % p

    def equal(s, bit):
        P = fourth_root.second(E, s)[2]
        return fourth_root.attempt(E, E.add(P, P) if not bit else E.neg(E.add(P, P)), s, bit)
    c = {f"case-{('other', 'square')[sq]}-{('even', 'odd')[odd]}":
         lambda k=(sq, odd): (until(lambda u: (E.is_square(first(u)), u & 1) == k, any), any()) for sq in (0, 1) for odd in (0, 1)}
    for k, f in elements(p, r).items():
        c["u:" + k], c["v:" + k] = lambda f=f: (f(), any()), lambda f=f: (any(), f())
        c |= {"s:" + k: lambda f=f: with_s(f())} if k != "0" else {}
    c |= {"u-v:0": lambda: (0, 0), "points-equal": lambda: until(bool, lambda: equal(any(), r.getrandbits(1))),
          "points-opposite": lambda: until(bool, lambda: fourth_root.attempt(E, None, any(), r.getrandbits(1)))}
    c |= {"s:pole": lambda S=S: with_s(r.choice(S))} if (S := roots([1, 14, 1], p)) else {}
    kinds = ("1", "-1", "one-bit", "small") * ("inverse" not in op)
    name = "written" if "written" in op else "fourth"
    return c | {"power:" + k: lambda S=S: with_s(r.choice(S)) for k in kinds if (S := solved(E, name, k, 4))}


def classes(set, op, name, size, r):
    E = {"p384": P384, "p521": P521}[set]
    p, L = E.p, E.L
    if name in "XY":                                  # a field element, in little-endian words
        return {k: lambda f=f: f().to_bytes(size, "little") for k, f in (inputs.patterns(p, r) | values(p, r) | {"0": lambda: 0}).items()}
    if size != 2 * L:
        return None
    join = lambda *h: derive.pad(E, h, r)
    any, above = lambda: r.randrange(p), lambda: r.randrange(p, 1 << p.bit_length())
    c = {k: f for k, f in inputs.octets(size, r).items() if k in "random fixed 0 -1 one-bit sparse 0101 bytes-equal words-equal".split()}
    c |= {"h0-above": lambda: join(above(), any()), "h1-above": lambda: join(any(), above()), "both-above": lambda: join(above(), above()),
          "both-p": lambda: join(p, p), "halves-equal": lambda: r.randbytes(L) * 2,
          "complement": lambda: (h := r.randbytes(L)) + bytes(255 - x for x in h)}
    if op.startswith("derive"):
        c |= {k: lambda f=f: join(*derive.unmix(E, *f())) for k, f in pairs(E, op, r).items()}
    if op.startswith("fourth"):
        c |= {k: lambda f=f: join(*f()) for k, f in fourth(E, op, r).items()}
    return c
