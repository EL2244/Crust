#!/usr/bin/env python3
"""Usage, in the folder above: javac -cp JAR make/Verify.java && make/make.py JAR:make
JAR is bcprov-jdk18on-1.87.jar. Writes small.vec, sets.vec and keys.vec. Keys and signatures come from
tools/random/Sp800208.py, and verdicts for n = 32 are compared with those of Bouncy Castle."""
import os, random, subprocess, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../tools/random"))
from Sp800208 import Family, Module, be, ceremony, external, x

rng = random.Random(800208)
java = subprocess.Popen(["java", "-cp", sys.argv[1], "Verify"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
SETS = {(k, h, 0): first + i for k, first in enumerate((1, 13, 16, 19), 1) for i, h in enumerate((10, 16, 20))}
SETS |= {(k, h, d): first + i for k, first in enumerate((1, 33, 41, 49), 1)
         for i, (h, d) in enumerate(((20, 2), (20, 4), (40, 2), (40, 4), (40, 8), (60, 3), (60, 6), (60, 12)))}

def op(name, p):
    return f"{name} {SETS[p]}" if p in SETS else f"{name}* {p[0]} {p[1]}" + f" {p[2]}" * (p[2] > 0)

def verify(p, sig, m, pk, expected):
    if p[0] % 2:
        print(SETS.get(p, 0), *p, x(sig), x(m), x(pk if p in SETS else pk[4:]), file=java.stdin, flush=True)
        assert java.stdout.readline().strip() == expected
    return f"{op('XMSS' + 'MT' * (p[2] > 0) + '_verify', p)} {x(sig)} {x(m)} {x(pk)} => {expected}"

def single(k, h):
    f, p, m, i = Family(k), (k, h, 0), rng.randbytes(40), rng.randrange(2**h)
    key = Module(f, h, 1, 0, 0, *(rng.randbytes(f.n) for _ in range(3)))
    key.idx, pk = i, be(SETS.get(p, h), 4) + key.root + key.seed
    yield f"{op('XMSS_keyGen', p)} {x(key.s)} {x(key.prf)} {x(key.seed)} {i} {x(m)} => 0 {x(pk)} {x(sig := key.sign(m, 4))}"
    yield verify(p, sig, m, pk, "b1")

def distributed(k, h, count, skips):
    f, p, m = Family(k), (k, h, 2), rng.randbytes(40)
    line, pk, made = ceremony(rng, f, h, count, skips, SETS.get(p, 0))
    yield line
    if len(made) == count > 0:
        line, sig = external(f, h, made, count - 1, rng.randrange(2**(h // 2)), m, SETS.get(p, 0))
        yield from (line, verify(p, sig, m, pk, "b1"), verify(p, sig, m + b"\0", pk, "b0"))

def layered(p):
    """A signature from one module for each layer."""
    (k, h, d), f, m = p, Family(p[0]), rng.randbytes(40)
    idx, e, seed, pk, sig = rng.randrange(2**h), h // d, rng.randbytes(f.n), bytes(4 + 2 * f.n), b""
    keys = []
    for L in reversed(range(d)):
        key = Module(f, h, d, L, idx >> (L + 1) * e, *(rng.randbytes(f.n) for _ in "ab"), seed, keys[0].root if keys else None)
        name = op("XMSS'_keyGen", p)
        yield f"{name} {L} {key.t} {x(pk)} {x(key.s)} {x(seed)} {x(key.prf)} => {key.shown()} {x(be(SETS[p], 4), key.own, seed)}"
        pk = pk if keys else be(SETS[p], 4) + key.own + seed
        keys.append(key)
    message = m
    for key in reversed(keys):
        key.idx = idx >> key.L * e
        before, part, name = key.secret(), key.sign(message), op("XMSS'_sign", p)
        yield f"{name} {x(message)} {key.L} {before} => {key.shown()} {x(part)}"
        sig, message = sig + part[(-(-h // 8) + f.n) * (key.L > 0):], key.own
    yield verify(p, sig, m, pk, "b1")

def small():
    yield from single(1, 2)
    yield from distributed(1, 4, 2, [0, 2, 0, 0])
    yield from distributed(2, 4, 4, [0, 0, 0, 0])
    yield from distributed(2, 4, 5, [0, 0, 0, 0, 0])
    yield from distributed(1, 4, 2, [1, 0, 0, 0])
    yield from distributed(2, 4, 1, [3, 0, 0, 0, 0])
    yield from distributed(2, 4, 1, [4])
    yield from distributed(2, 4, 0, [])

def sets():
    for p, oid in SETS.items():
        (k, h, d), f = p, Family(p[0])
        s, prf, seed, m = (*(rng.randbytes(f.n) for _ in range(3)), rng.randbytes(rng.randrange(100)))
        root, sig = f.signature(h, d or 1, -(-h // 8) if d else 4, rng.randrange(2**h), s + seed, prf, seed, m, lambda: rng.randbytes(f.n))
        yield verify(p, sig, m, be(oid, 4) + root + seed, "b1")
        yield verify(p, sig[:-1] + bytes([sig[-1] ^ 1]), m, be(oid, 4) + root + seed, "b0")

def keys():
    for k in 1, 2, 3, 4:
        yield from single(k, 10 if k < 3 else 5)
        yield from distributed(k, 6, 2, [1, 0, 2, 0, 0, 0, 0])
        yield from layered((k, 20, 4))
    yield from layered((1, 60, 12))
    yield from distributed(1, 20, 1, [0])

if __name__ == "__main__":
    for name, lines in ("small", small), ("sets", sets), ("keys", keys):
        open(f"{name}.vec", "w").writelines(line + "\n" for line in lines())
