"""The maps of this folder against the note's test vectors and those of RFC 9380, and the parameters of the curves."""
import json
import pathlib
import re

from counted import Field
from curves import P256, P384, P521, is_prime
from programs import sixth_root, swu, total_twice, two_symbols

NOTE = pathlib.Path(__file__).resolve().parents[2]
VECTORS = NOTE / "vectors"
RFC9380 = NOTE.parent / "000014-standards" / "vectors" / "Rfc9380" / "appendix.txt"


def load(name, E, key="vectors"):
    return json.loads((VECTORS / name).read_text())[E.name][key]


def elements(E, text):
    L, data = (E.p.bit_length() + 7) // 8, bytes.fromhex(text)
    mask = (1 << E.p.bit_length()) - 1
    return [(int.from_bytes(data[i:i + L], "big") & mask) % E.p for i in range(0, len(data), L)]


def encode(E, P, compressed):
    L = (E.p.bit_length() + 7) // 8
    if P is None:
        return "00" if compressed else "00" * 2 * L
    x, y = (c.to_bytes(L, "big").hex() for c in P)
    return f"{2 + (P[1] & 1):02x}{x}" if compressed else x + y


for E in (P256, P384, P521):
    # A point of prime order N, with N the only multiple of N in the Hasse interval.
    assert is_prime(E.p) and is_prime(E.N) and E.mul(E.N, E.total(1)) is None and E.tau**2 <= 4 * E.p
    print(E.name, "order", "p mod 16 =", E.p % 16, "p mod 9 =", E.p % 9)

for E in (P384, P521):
    F = Field(E)
    for v in load("derive.json", E):
        h0, h1 = elements(E, v["input"])
        assert encode(E, E.derive((h0 + h1) % E.p, (h0 + 2 * h1) % E.p), True) == v["output"]
    for v in load("fourth-root.json", E):
        assert encode(E, E.fourth_root(*elements(E, v["input"])), True) == v["output"]
    maps = {"total_branch": E.total}
    for program in (total_twice, two_symbols, sixth_root):
        maps[program.__name__] = lambda u, v, program=program: F.point(program(F, u, v))
    seen = set()
    for v in load("baselines.json", E):
        if v["map"] in maps:
            seen.add(v["map"])
            assert encode(E, maps[v["map"]](*elements(E, v["input"])), False) == v["output"]
    suite, Z = {"P-384": ("P384", -12), "P-521": ("P521", -4)}[E.name]   # RFC 9380, sections 8.3 and 8.4
    text = re.sub(r"\n {13}", "", RFC9380.read_text()).split(f"suite   = {suite}_XMD")[2].split("suite   =")[0]
    cases = re.findall(r"u\[0\] += (\w+)\s+Q\.x += (\w+)\s+Q\.y += (\w+)", text)
    assert len(cases) == 5 and all(swu(E, Z, int(u, 16)) == (int(x, 16), int(y, 16)) for u, x, y in cases)
    seen.add("simplified SWU (RFC 9380)")
    print(E.name, "vectors agree: DERIVE, fourth-root map,", ", ".join(sorted(seen)))
