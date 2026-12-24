"""Test cases for code/c.    cases.py 384|521 [count [seed]]

Prints lines "name input output" in hexadecimal: stored vectors, edge cases, and count random inputs for each map."""
import functools
import itertools
import json
import random
import re
import sys
from pathlib import Path

import baselines
import edges
import maps
from curves import P384, P521

NOTE = Path(__file__).resolve().parents[2]
RFC9380 = NOTE.parent / "000014-standards/vectors/Rfc9380"


def rfc9380_vectors(E):
    """(kind, dst, message, point) for the suites of the curve; the kind is RO or NU."""
    suite = E.name.replace("-", "") + r"_XMD:SHA-\d+_SSWU_(RO|NU)_"
    text = re.sub(r"\n {13}", "", (RFC9380 / "appendix.txt").read_text())
    for kind, dst, body in re.findall(rf"suite += {suite}\n +dst += (\S+)\n(.*?)(?=\nJ\.|\Z)", text, re.S):
        for message, x, y in re.findall(r"msg += ?(\S*)\n +P\.x += (\w+)\n +P\.y += (\w+)", body):
            yield kind, dst.encode(), message.encode(), (int(x, 16), int(y, 16))
    for name in ("go.vec", "rust.vec"):
        for kind, dst, message, x, y in re.findall(rf"^{suite} x(\w*) x(\w*) => (\d+) (\d+)$", (RFC9380 / name).read_text(), re.M):
            yield kind, bytes.fromhex(dst), bytes.fromhex(message), (int(x), int(y))


def rfc9380_inputs(E, kind):
    """The expanded messages; fails unless the reference gives the stored point."""
    wide, H = baselines.SUITES[E.name]
    f, length = (baselines.hash_to_curve, 2 * wide) if kind == "RO" else (baselines.encode_to_curve, wide)
    for _, dst, message, P in (row for row in rfc9380_vectors(E) if row[0] == kind):
        data = baselines.expand_message_xmd(H, message, dst, length)
        assert f(E, data) == P
        yield data


def numbers(E, length):
    """Numbers of the given length in bytes around the places where a reduction or a carry changes."""
    p, top = E.p, 256**length
    near = [0, p, (p + 1) // 2, 1 << p.bit_length(), top, top // p * p, top // 2]
    powers = [1 << k for k in range(8, 8 * length, 29)] + [1 << k for k in range(32, 8 * length, 32)]
    short = {a + d for a in near for d in (-2, -1, 0, 1, 2)}
    long = {x for a in powers for x in (a - 1, a, top - a, p - a, p + a, a * p - 1, a * p, a * p + 1)}
    return [[a.to_bytes(length, "big") for a in sorted(group) if 0 <= a < top] for group in (short, long)]


def inputs(E, name, length, count, rng):
    L, wide, p = E.L, baselines.SUITES[E.name][0], E.p
    pairs = lambda rows: [E.bytes(a) + E.bytes(b) for a, b in rows]
    if name.endswith("_x2"):
        single = list(inputs(E, name[:-3], length // 2, count, rng))
        yield from (a + b for a, b in zip(single, rng.sample(single, len(single))))
        return
    size = wide if name.startswith("sswu") else L
    short, long = numbers(E, size)
    if length == size:
        yield from short + long
    else:
        yield from (a + b for a, b in itertools.product(short[::2], short[1::2] + short[:1]))
        yield from (x for a, b in zip(long, rng.sample(long, len(long))) for x in (a + b, a + a))
        for u in [rng.randrange(p) for _ in range(8)]:     # equal and opposite elements
            yield from (u.to_bytes(size, "big") + v.to_bytes(size, "big") for v in (u, p - u))
    if name.startswith(("derive", "fourth_root")):
        for file in ("derive.json", "fourth-root.json"):
            yield from (bytes.fromhex(row["input"]) for row in json.loads((NOTE / "vectors" / file).read_text())[E.name]["vectors"])
    if name.startswith("fourth_root"):
        yield from pairs(edges.fourth_root_unused_zero(E))
    if name.startswith("sswu"):
        yield from rfc9380_inputs(E, "NU" if length == wide else "RO")
        poles = [(u + k * p).to_bytes(wide, "big") for u in edges.sswu_exceptions(E) for k in (0, 2**100)]
        yield from poles if length == wide else (a + b for a, b in itertools.product(poles + [short[7]], repeat=2))
    if name.startswith("sswu_hash"):
        yield from (a.to_bytes(wide, "big") + b.to_bytes(wide, "big") for a, b in edges.sswu_coincidences(E))
    if name.startswith("sixth_root"):
        yield from pairs(edges.sixth_root_collisions(E))
    if name == "two_symbols":
        yield from pairs(edges.two_symbols_poles(E))
    if name == "swiftec":
        yield from (bytes([data[0] | sign]) + data[1:] for data in pairs(edges.swiftec_poles(E)) for sign in (0, 0x80))
    yield from (rng.randbytes(length) for _ in range(count))


def main(curve, count=100, seed=0):
    E = {"384": P384, "521": P521}[curve]
    value = functools.cache(lambda f, data: f(data))
    for name, (length, f) in maps.table(E).items():
        for data in inputs(E, name, length, int(count), random.Random(int(seed))):
            print(name, data.hex(), value(f, data).hex())


if __name__ == "__main__":
    main(*sys.argv[1:])
