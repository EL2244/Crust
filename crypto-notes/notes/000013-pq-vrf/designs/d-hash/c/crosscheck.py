"""Usage: vrf vectors | python3 crosscheck.py

Rebuilds the C program's keys, outputs, proofs and schedules with ../ref.py. The two use different
byte encodings, so ref.py's hash calls are re-encoded here. Its trees, schedule, arithmetic and verifiers are untouched.
"""
import os, sys
from fractions import Fraction
from hashlib import sha256
from unittest.mock import patch
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import ref
from ref import U, I, N
def H(label, *parts): return sha256(U(1 + b"rsclty".index(label)) + b"".join(parts)).digest()
def step(x, k=1):
    for _ in range(k): x = H(b"c", x)
    return x
def out(pk, pos, x, m):
    if lot: m = m[1:33] + bytes(12) + U(b"gv".index(m[:1])) + m[-36:]
    return H(b"y", pk, U(pos // key.L), U(pos % key.L + 1), x, ref.V(m))
ref.H, ref.step, ref.out = H, step, out
def table(seed, chains, L):
    with patch("os.urandom", lambda n: seed if n == 32 else H(b"r", seed)[:n]): return ref.Table(chains, L)

count = dict.fromkeys(("tree", "open", "lottery", "win", "gap"), 0)
for line in sys.stdin:
    kind, *a = line.split(); a = [bytes.fromhex(v[1:]) if v[0] == "x" else int(v) for v in a]; count[kind] += 1
    if kind == "tree":
        L, mixed, seed, pk = a; key, lot = table(seed, N // L, L), None
        assert key.pk == pk
    elif kind == "open":
        slot, m, y, proof = a; pos = ref.interleaved(slot, key.C, L) if mixed else slot
        assert key.prove(pos) == proof and key.eval(pos, m) == y == ref.verify(pk, key.C, L, pos, m, proof)
    elif kind == "lottery":
        n, seed, pk, account = a[4:]; lot = ref.Lottery(*a[:4]); key = table(seed, lot.C, lot.L)
        beacon = lambda e: sha256(U(e) + account).digest()
        wins = lot.candidates(key, account, beacon)
        assert key.pk == pk and len(wins) == n
    elif kind == "win":
        slot, y, ticket = a; at, pos, value = wins.pop(0)
        assert at == slot and key.prove(pos) == ticket
        assert value == lot.cap*Fraction(I(y), 2**256) == lot.verify(pk, account, beacon, slot, ticket)
    else: assert ref.gap(I(a[1]), Fraction(1, 1000), N) == a[0]
assert all(count.values())
print(f"ref.py agrees on {count['tree'] + count['lottery']} full keys, {count['open']} openings, {count['win']} tickets and {count['gap']} gaps at boundaries")
