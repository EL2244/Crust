"""Compares the reference with the definitions in lean/Spec, run by lean/Runner.lean (lake build runner).
    against_lean.py [count]"""
import itertools
import random
import subprocess
import sys
from pathlib import Path

import baselines
import cases
import derive
import fourth_root
from curves import P384, P521, small_curves
from isogeny import swiftec_constants

RUNNER = Path(__file__).resolve().parents[2] / "lean/.lake/build/bin/runner"


def questions(E, inputs, rng):
    """Triples: the operation, its arguments, and a test of the numbers returned."""
    c, p = fourth_root.constants(E), E.p
    yield "constants", [], lambda out: out == [E.ETA, E.X0, E.X1, c.B, c.BINV, c.K, c.SQRT2]
    for data in inputs:
        u, v = E.elements(data)
        s, t = derive.mix(E, u, v)
        number, P, Q = int.from_bytes(data, "big"), derive.form_b(E, s, t), fourth_root.written(E, u, v)
        yield "derive", [number], lambda out, s=s, t=t, P=P: out[:2] == [s, t] and E.affine(*out[5:]) == P
        yield "forms", [s, t], lambda out, P=P: E.affine(*out[:3]) == P == tuple(out[3:5]) == tuple(out[5:7]) == tuple(out[9:]) and E.div(*out[7:9]) == P[0]
        yield "map", [number], lambda out, Q=Q: E.affine(*out) == Q
        bit, z = rng.getrandbits(1), rng.randrange(1, p)
        yield "try", [*P, bit, z], lambda out, r=derive.attempt(E, P, bit, z): out == (r and list(r))
        same = lambda R: lambda out: out == (R and list(R))
        yield "total", [u, v], same(baselines.total_twice(E, u, v))
        yield "symbols", [u, v], same(baselines.two_symbols(E, u, v))
        yield "almost", [baselines.sswu_z(E) % p, u, v], same(baselines.sswu_twice_almost(E, u, v))
        if E is P521:
            k = swiftec_constants(E)
            yield "swift", [u, v, bit, k.a, k.b, *k.X, *k.Y, *k.K[:2], *k.M, *k.N], same(baselines.swiftec(E, u, v, bit))
        for point, coin in itertools.product({Q, None}, (z, 0)):      # the identity is written as no coordinates
            yield "unmap", [*(point or ()), coin, bit], same(fourth_root.attempt(E, point, coin, bit))


def main(count=200):
    rng, total = random.Random(3), 0
    runs = [(E, E.name, cases.inputs(E, "derive_b", 2 * E.L, int(count), rng)) for E in (P384, P521)]
    runs += [(E, f"{E.p:x},{E.b:x}", map(bytes, itertools.product(range(E.p), repeat=2))) for E in small_curves([47, 79], 1)]
    for E, name, inputs in runs:
        asked = list(questions(E, inputs, rng))
        lines = [" ".join([name, op, *(f"{a:x}" for a in arguments)]) for op, arguments, _ in asked]
        answers = subprocess.run(RUNNER, input="\n".join(lines) + "\n", text=True, capture_output=True, check=True).stdout.splitlines()
        for line, (*_, agrees), answer in zip(lines, asked, answers, strict=True):
            if not agrees(None if answer == "none" else [int(a, 16) for a in answer.split()]):
                sys.exit(f"FAIL {line} gives {answer}")
        total += len(lines)
    print("PASS", total, "answers agree")


if __name__ == "__main__":
    main(*sys.argv[1:])
