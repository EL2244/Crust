#!/usr/bin/env python3
"""Attacks on the design's reference code, at full parameters.   attacks.py parity [unchecked] | lean | aes
With "unchecked", the auditors' test of the parity bit is taken out of ref.py in memory."""
import os, random, sys, types
sys.dont_write_bytecode = True; DIR = os.path.dirname(os.path.abspath(__file__))+"/../../designs/d-sys-transparency"; sys.path.insert(0, DIR)
CHECKED = sys.argv[2:] != ["unchecked"]; source = open(DIR+"/ref.py").read()
if not CHECKED: source = source.replace('raise ValueError("rejected: parity")', "pass").replace('return "rejected: parity"', "pass")
K = types.ModuleType("kt"); K.__file__ = DIR+"/ref.py"; exec(source, K.__dict__); os.urandom = random.Random(1).randbytes
np, le, xs = K.np, K.le, range(2**15)
def parity():
    # The server's seed says "odd", but it files and proves the even form. Clients believe the seed.
    key = K.Ascon(1); filed = K.E(key.ka, K.Ascon.blocks(key.pk, xs)); tree = set(map(le, filed))
    print("direct proof accepted:", K.lookup(key, [7])[0], "; names whose proved label is vacant:", sum(le(y) not in tree for y in key.labels(xs)), "of", len(xs), flush=True)
    old = K.Ascon(1)
    try: verdict = K.list_proof(K.Ascon.rotation(old.pk, key.pk), np.hstack([old.labels(xs), filed]), [old, key])[0]
    except ValueError as e: verdict = f"False ({e})"
    print("alternating VRF, rotation accepted:", verdict, flush=True)
    before, d, p = K.live(K.Entries(K.Ascon(), K.REGISTERED, 0, xs))
    audit = K.audit(before, K.Entries(key, K.CARRIED, 4, xs, d, filed, p)); print("anchored directory, rotation:", audit)
    assert not CHECKED or verdict is not True and audit != "accepted"
def lean():
    # Two keys in one slim proof, the stolen one first. The thief needs only the old key and the proof.
    from lean import Lean
    old, new = K.Ascon(1), K.Ascon(0); P, stmt = Lean("rotation", 1024, 9, 13, 116), (K.rand(), old.pk, new.pk)
    c = lambda w: K.Ascon.key_check(old.pk, w[:512]) + K.Ascon.key_check(new.pk, w[512:])
    pi = P.prove(stmt, c, old.w | new.w << 512); x, f = le(pi), []
    for n, k in P.layout: f.append(K.cut(x, n, k)); x >>= n*k
    tree = dict(zip(P.copath(f[6][0]), f[4]))
    for i in range(13): p = 2 if (i, 2) in tree else 3; tree[i, p ^ 1] = tree[i, p] ^ old.k      # fresh coins would not help
    w = P.expand(P.salt(stmt), tree)[1][0] ^ f[0][0] << 128
    print("slim proof on (old key, new key): accepted", P.verify(stmt, c, pi), "; the thief reads the new key:", (w >> 512) % 2**128 == new.k)
def aes():
    ok = lambda k, w: not any(K.Aes.key_check(k.pk, K.cut(w, 1, 1088))); keys = [K.Aes() for _ in range(60)]; k = keys[0]
    print("AES constraints hold on OpenSSL's labels:", sum(ok(k, k.w) for k in keys), "of 60 keys", flush=True)
    free = [i for i in range(1088) if ok(k, k.w ^ 1 << i)]
    print("witness bits that can be flipped:", free, "; all are norm hints:", all(i >= 448 and (i-448) % 320 >= 256 for i in free))
    pk, n = k.pk, 0
    for i in range(128): k.pk = (pk[0], pk[1] ^ 1 << i, pk[2]); n += ok(k, k.w)
    print("label bits that can be flipped:", n); assert not free and not n
globals()[sys.argv[1]]()
