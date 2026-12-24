#!/usr/bin/env python3
"""Usage, in the folder above: javac -cp JAR make/Vectors.java && make/make.py JAR:make botan [NAME]
JAR is bcprov-jdk18on-1.87.jar, and botan is the command of Botan 2.19.3. Writes small.vec, sets.vec, keys.vec and
botan.vec, or only NAME.vec. The keys that the two libraries generate are new in each run."""
import base64, os, random, subprocess, sys, tempfile
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../tools/random"))
from Rfc8391 import Family, be, x

rng = random.Random(8391)  # the Mersenne Twister
java = subprocess.Popen(["java", "-cp", sys.argv[1], "Vectors"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
SINGLE = [(k, h, 0) for k in (1, 2, 3, 4) for h in (10, 16, 20)]
MULTI = [(k, h, d) for k in (1, 2, 3, 4) for h, d in ((20, 2), (20, 4), (40, 2), (40, 4), (40, 8), (60, 3), (60, 6), (60, 12))]
NAMES = {1: "SHA2_%d_256", 2: "SHA2_%d_512", 3: "SHAKE_%d_256", 4: "SHAKE_%d_512"}
unhex = lambda s: bytes.fromhex(s[1:])

def ask(*words):
    print(*words, file=java.stdin, flush=True)
    return java.stdout.readline().split()

def botan(*args):
    return subprocess.run([sys.argv[2], *args], capture_output=True, check=True).stdout

def oid(p):
    return next((sets.index(p) + 1 for sets in (SINGLE, MULTI) if p in sets), 0)

def op(name, p):
    k, h, d = p
    return f"XMSS{'MT' * (d > 0)}_{name}" + (f" {oid(p)}" if oid(p) else f"* {k} 16 {h}" + f" {d}" * (d > 0))

def verify(p, sig, m, pk):
    """A line with the verdict of Bouncy Castle, with which Botan has to agree where it has the parameter set."""
    [verdict] = ask("verify", *p, x(sig), x(m), x(pk if oid(p) else pk[4:]))
    if p in SINGLE:
        with tempfile.TemporaryDirectory() as t:
            der = lambda tag, body: bytes([tag]) + (b"\x81" if len(body) > 127 else b"") + bytes([len(body)]) + body
            key = der(0x30, bytes.fromhex("300b060904007f000f01010d00") + der(3, b"\0" + der(4, pk)))
            for name, data in ("k", key), ("m", m), ("s", base64.b64encode(sig)):
                open(f"{t}/{name}", "wb").write(data)
            assert (b"invalid" in botan("verify", f"{t}/k", f"{t}/m", f"{t}/s")) == (verdict != "b1")
    return f"{op('verify', p)} {x(sig)} {x(m)} {x(pk)} => {verdict}"

def damaged(s, lo, hi):
    i = rng.randrange(lo, hi)
    return s[:i] + bytes([s[i] ^ 1 << rng.randrange(8)]) + s[i + 1:]

def signed(p, count, keep):
    """A key of Bouncy Castle and those of its first signatures whose indices are in keep."""
    s, prf, root, seed, pk, *rest = ask("sign", *p, count)
    pk = unhex(pk) if oid(p) else be(p[1], 4) + unhex(pk)
    yield f"{op('keyGen', p)} {s} {prf} {seed} => 0 {prf} {root} {seed} {x(pk)}"
    for i in keep:
        yield f"{op('sign', p)} {i} {s} {prf} {root} {seed} {rest[2 * i]} => {i + 1} {rest[2 * i + 1]}"
        yield verify(p, unhex(rest[2 * i + 1]), unhex(rest[2 * i]), pk)

def built(p, idx, whole=False, top=0):
    """A signature that is put together here, on a tree whose other nodes are random unless whole is set."""
    k, h, d = p
    f = Family(k)
    s, prf, seed, m = (*(rng.randbytes(f.n) for _ in range(3)), rng.randbytes(rng.randrange(100)))
    root, sig = f.signature(h, d or 1, -(-h // 8) if d else 4, idx, s, prf, seed, m,
                            None if whole else lambda: rng.randbytes(f.n), top)
    return (sig, m, be(oid(p), 4) + root + seed), f"{op('sign', p)} {idx} {x(s)} {x(prf)} {x(root)} {x(seed)} {x(m)} => {idx + 1} {x(sig)}"

def small():
    yield from signed((1, 2, 0), 4, [1, 2])
    yield from signed((3, 3, 0), 6, [5])
    yield from signed((1, 6, 3), 55, [27, 54])
    for p in (1, 10, 0), (1, 20, 2):
        (sig, m, pk), _ = built(p, 2**p[1] - 2)
        yield from (verify(p, *a) for a in ((sig, m, pk), (sig, m + b"\0", pk)))

def refusals(p):
    (sig, m, pk), _ = built(p, rng.randrange(2**p[1]))
    n, size = Family(p[0]).n, -(-p[1] // 8) if p[2] else 4
    yield verify(p, sig, m, pk)
    for lo, hi in (size - 1, size), (size, size + n), (size + n, len(sig) - n), (len(sig) - n, len(sig)):
        yield verify(p, damaged(sig, lo, hi), m, pk)
    for lo, hi in (4, 4 + n), (4 + n, 4 + 2 * n):
        yield verify(p, sig, m, damaged(pk, lo, hi))

def sets():
    for p in SINGLE + MULTI:
        yield verify(p, *built(p, rng.randrange(2**p[1]))[0])
    for p in (1, 10, 0), (2, 16, 0), (3, 20, 0), (4, 10, 0), (1, 20, 2), (2, 20, 2), (3, 40, 2), (4, 60, 3):
        yield from refusals(p)

def keys():
    for k in 1, 2, 3, 4:
        yield from signed((k, 4, 0), 16, [0, 7, 15])
        yield from signed((k, 5, 0), 12, [11])
        yield from signed((k, 4, 2), 16, [3, 4, 15])
        yield from signed((k, 10, 0), 700, [699])
        for h, d in (20, 4), (40, 8), (60, 12):
            yield from signed((k, h, d), 40, [39])
            checked, line = built((k, h, d), rng.randrange(2**h), whole=True)
            assert verify((k, h, d), *checked).endswith("b1")
            yield line
    yield from signed((1, 20, 2), 1030, [1029])
    yield from signed((1, 40, 4), 1, [0])

def from_botan():
    for k in 1, 2, 3, 4:
        with tempfile.TemporaryDirectory() as t:
            p, n = (k, 10, 0), Family(k).n
            key = botan("keygen", "--algo=XMSS", "--params=XMSS-" + NAMES[k] % 10)
            open(f"{t}/k", "wb").write(key)
            key = base64.b64decode(b"".join(key.splitlines()[1:-1]))
            pk, prf, s = key[-4 * n - 8:-2 * n - 4], key[-2 * n:-n], key[-n:]
            yield f"{op('keyGen', p)} {x(s)} {x(prf)} {x(pk[-n:])} => 0 {x(prf)} {x(pk[4:-n])} {x(pk[-n:])} {x(pk)}"
            for i in range(2):
                m = rng.randbytes(50)
                open(f"{t}/m", "wb").write(m)
                sig = base64.b64decode(botan("sign", f"{t}/k", f"{t}/m"))
                idx = int.from_bytes(sig[:4], "big")
                yield f"{op('sign', p)} {idx} {x(s)} {x(prf)} {x(pk[4:-n])} {x(pk[-n:])} {x(m)} => {idx + 1} {x(sig)}"
                yield verify(p, sig, m, pk)

def affordable(line):
    """Trees of height 10 and more than four layers are computed in full only with SHA2-256, but for Botan's keys."""
    name, number = line.split()[:2]
    return "*" in name or "verify" in name or int(number) in ((1, 2, 4, 5, 8, 10, 18, 26) if "MT" in name else (1,))

if __name__ == "__main__":
    for name, lines in ("small", small), ("sets", sets), ("keys", keys), ("botan", from_botan):
        sys.argv[3:] in ([], [name]) and open(f"{name}.vec", "w").writelines(
            line + "\n" for line in lines() if affordable(line) or name == "botan" and "keyGen" in line)
