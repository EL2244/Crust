"""Writes vectors/*.json; with --check, compares them."""
import hashlib
import itertools
import json
import sys
from pathlib import Path

import derive
import edges
import fourth_root
import maps
from curves import P384, P521

VECTORS = Path(__file__).resolve().parents[2] / "vectors"


def case(E, s, t):
    """The element used and the abscissa returned."""
    if E.is_square(E.g(E.X0 - E.ETA * s * s)):
        return "s, x'" if s & 1 else "s, x"
    return "t, x" if E.is_square(E.g(E.X0 + E.ETA * t * t)) else "t, x'"


def common_inputs(E):
    p, L, seen = E.p, E.L, set()
    for k in itertools.count():                       # every case of DERIVE, with both parities of t
        data = hashlib.shake_256(b"vector %d" % k).digest(2 * L)
        s, t = derive.mix(E, *E.elements(data))
        if (key := (case(E, s, t), t & 1)) not in seen:
            seen.add(key)
            yield f'SHAKE256("vector {k}")', data
        if len(seen) == 8:
            break
    bad = edges.first(lambda s: s if case(E, s, 0)[0] == "t" else None, 1)
    for label, s, t in [("s = 0, t = 0", 0, 0), ("s = 0, t = 1", 0, 1), (f"s = {bad}, t = 0", bad, 0),
                        (f"s = {bad}, t = 1", bad, 1), (f"s = {bad}, t = p - 1", bad, p - 1)]:
        yield label, halves(E, *derive.unmix(E, s, t))
    for label, h0, h1 in [("h0 = p, h1 = p", p, p), ("h0 = p + 1, h1 = 0", p + 1, 0), ("h0 = 1, h1 = p", 1, p),
                          ("h0 = p, h1 = 5", p, 5), ("h0 = 2^(8L) - 2, h1 = 2^(8L) - 5", 256**L - 2, 256**L - 5),
                          ("all bytes 0xff", 256**L - 1, 256**L - 1)]:
        yield label, halves(E, h0, h1)


def halves(E, h0, h1):
    return E.bytes(h0) + E.bytes(h1)


def derive_vectors(E):
    L, P = E.L, E.bytes(E.p)
    inputs = [*common_inputs(E),
              ("h0 = 0xabab..ab, h1 = p", b"\xab" * L + P), ("h0 = p, h1 = 0xabab..ab", P + b"\xab" * L),
              ("h0 = 0xfefe..fe, h1 = 0x5555..55", b"\xfe" * L + b"\x55" * L), ("h0 = 0xffff..ff, h1 = 7", b"\xff" * L + E.bytes(7)),
              *((label, halves(E, *pair)) for label, pair in edges.derive_lines(E)),
              ("h0 = 0xaaaa..aa, h1 = 0x5555..55", b"\xaa" * L + b"\x55" * L)]
    for label, data in inputs:
        s, t = derive.mix(E, *E.elements(data))
        c = case(E, s, t)
        yield dict(label=label, input=data.hex(), s=hex(s), t=hex(t), good=c[0] == "s", sq=c != "t, x'", other=c[-1] == "'",
                   case=c, output=E.compress(derive.derive(E, data)).hex())


def try_vectors(E):
    for k, c, z in itertools.product(range(4), (0, 1), (2, 3, 4, 5)):
        P = derive.derive(E, hashlib.shake_256(b"point %d" % k).digest(2 * E.L))
        pair = derive.attempt(E, P, c, z)
        yield dict(point=E.compress(P).hex(), c=c, z=z, accept=bool(pair), **(dict(s=hex(pair[0]), t=hex(pair[1])) if pair else {}))


def fourth_root_vectors(E):
    p, seen = E.p, set()
    pairs = [("u = 1, v = 1", (1, 1)), ("u = p + 1, v = p", (p + 1, p)), ("u = p, v = p + 1", (p, p + 1)), ("u = 0, v = 1", (0, 1)),
             ("u = 1, v = 0", (1, 0)), ("u = 2^(8L) - 1, v = 0", (256**E.L - 1, 0)), *edges.fourth_root_poles(E)]
    common = [(label if "SHAKE" in label else "the input of DERIVE's vector " + label, data) for label, data in common_inputs(E)]
    for label, data in common + [(label, halves(E, *pair)) for label, pair in pairs]:
        if data not in seen:
            seen.add(data)
            u, v = E.elements(data)
            yield dict(label=label, input=data.hex(), output=E.compress(fourth_root.written(E, u, v)).hex(),
                       inverse_in_power=E.compress(fourth_root.almost(E, u, v)).hex())


def baseline_vectors(E):
    none = lambda E: []
    kinds = {"total_branch": none, "total_twice": none, "two_symbols": edges.two_symbols_poles, "swiftec": edges.swiftec_poles,
             "sixth_root": edges.sixth_root_collisions, "sixth_root_inverse_in_power": edges.sixth_root_collisions}
    for name, (length, f) in maps.table(E).items():
        if name == "sswu_hash_inverse_in_power":
            for u0, u1 in [(2, 3), *edges.sswu_coincidences(E)[:24:2]]:
                data = u0.to_bytes(length // 2, "big") + u1.to_bytes(length // 2, "big")
                yield dict(map=name, input=data.hex(), output=f(data).hex())
        if name in kinds:
            special = [halves(E, *pair) for pair in [*kinds[name](E)][-6:]]
            for data in [hashlib.shake_256(b"vector %d" % k).digest(length) for k in range(8)] + [bytes(length)] + special:
                yield dict(map=name, input=data.hex(), output=f(data).hex())


def files():
    curves = (P384, P521)
    yield "derive.json", {E.name: dict(ETA=hex(E.ETA), X0=hex(E.X0), X1=hex(E.X1), vectors=list(derive_vectors(E)),
                                       try_vectors=list(try_vectors(E))) for E in curves}
    yield "fourth-root.json", {E.name: dict(vectors=list(fourth_root_vectors(E))) for E in curves}
    yield "baselines.json", {E.name: dict(vectors=list(baseline_vectors(E))) for E in curves}


def text(content):
    return json.dumps(content, indent=1) + "\n"


def check():
    for name, content in files():
        if (VECTORS / name).read_text() != text(content):
            sys.exit(f"vectors/{name} differs from what the reference computes")


if __name__ == "__main__":
    if sys.argv[1:] == ["--check"]:
        check()
    else:
        for name, content in files():
            (VECTORS / name).write_text(text(content))
