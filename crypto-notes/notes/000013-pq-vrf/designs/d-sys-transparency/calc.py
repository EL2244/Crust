#!/usr/bin/env python3
"""Prints the computed and estimated numbers in README.md. Measured figures are read from ref.out and time.out."""
import json, math, os, re, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path += [HERE+"/../../model", HERE+"/../d-symmetric", HERE+"/../../analysis/a-cipher-modes"]
import voleith as V, crtmask, lean, trees, circuits as C
lg, OUT, T = math.log2, open(HERE+"/ref.out").read()+open(HERE+"/time.out").read(), json.load(open(HERE+"/../../model/timings.json"))["ns"]
ENTRIES, RATE, EPOCH, NAMES = 1e11, 1250, 30, 3e9          # the last is our assumption
MONTH = RATE*30*86400
H8, H1, CALL = 2*(T["shake128_x8"]+10.3)/1e3, 2*T["shake128_x1"]/1e3, 0.1      # microseconds; the last is one cipher call with its affine map
def tree(n): return round(32*(lg(n)+0.33)) + 48            # one proof of presence or absence; ref.py checks the depth
def days(us, n): return us*n/8.64e10
BIG, SMALL = tree(ENTRIES), tree(NAMES+MONTH); BASE = 3*BIG + 144
SHAPE = dict(ascon=(512, 9, 40, 1, 6000), aes=(1088, 15, 16, 2, 24000))      # key witness, degree, label bytes, key calls, products a call

print("THE LIST PROOF, per row. Sumcheck, auditor's sum and hashing are measured; the rest is estimated")
LP = {}
for name, K, F, keys, calls, keccaks in (("ascon", C.ascon_rotation(1, 1), "ascon", 2, 2, 0), ("aes", C.aes_rotation(1), "aes", 2, 2, 0), ("anchor", C.anchor(1, 1), "ascon", 1, 4, 2),
                                         ("carry", C.carry([1]*4), "ascon", 2, 9, 5)):
    nu, check, fold, hashing = map(float, re.search(rf"time {name} 2\^(\d+).*sumcheck (\S+) .*sum (\S+), hashing the list (\S+)", OUT).groups()); nu = int(nu)
    l, d, _, kc, mults = SHAPE[F]; m = K.messages(nu); size = crtmask.price(keys*l, d).bytes + 55*m; assert f"list {name} 2^{nu}: (accepted, bytes) = (True, {size})" in OUT
    w = V.voleith(keys*l + 16*m, d, mults=keys*kc*mults); rest = hashing + keccaks*H8 + K.rows/8*0.0005 + 5*m/2**nu      # 0.5 ns a byte to transpose, 5 us a pad
    LP[name] = p, a, b = check + fold + rest + calls*CALL + w.prove_ms*1e3/2**nu, fold + rest + w.verify_ms*1e3/2**nu, size/2**nu; ands = sum(map(len, K.ands))
    print(f"  {name:8} {ands} ANDs, depth {K.depth}, 2^{nu} rows, {m} messages, {size} B (stock masks {V.voleith(keys*l+128*m, d).bytes}); sumcheck {check:.1f} us ="
          f" {check/ands*1e3:.2f} ns a gate; server {p:.1f} us, auditor {a:.2f} us, {b:.2f} B")

passes = [[*map(float, l.split()[1:])] for l in open(HERE+"/passes.out").read().splitlines()[1:]]
print(f"  the slowest pass of a sumcheck took up to {max(max(p)/min(p) for p in passes)-1:.0%} more than the fastest")

print("ROTATION")
us, MSM = (lambda cycles: cycles*0.35e-3), 1.08            # GLS254: 2023/1688, Table 2. Multi-scalar: nine additions a point
ROT = {"GLS254": (us(32822)+MSM, 2*us(1231)+2*MSM, 32), "Curve25519": (T["x25519"]/1e3+MSM, 8+2*MSM, 32),
       "ascon": (*LP["ascon"][:2], 40+LP["ascon"][2]), "aes": (*LP["aes"][:2], 16+LP["aes"][2])}
for name, (p, a, b) in ROT.items(): print(f"  {name:11} {p:.1f} us, {a:.2f} us, {b:.2f} B; all: {days(p, ENTRIES):.1f} and {days(a, ENTRIES):.2f} core-days, {b*ENTRIES/1e12:.2f} TB")
rows = 2*NAMES + MONTH; AP, AA, AB = (NAMES*x + rows*y for x, y in zip(LP["anchor"], LP["carry"])); AB += 200*NAMES + 20*rows
print(f"  anchored    {days(AP, 1):.1f} and {days(AA, 1):.2f} core-days, {AB/1e12:.2f} TB; per old entry {AP/(NAMES+MONTH):.0f} us ({NAMES+MONTH:.3g} entries); auditor keeps {200*(NAMES+MONTH)/1e12:.1f} TB;"
      f" {128*RATE*60/1e6:.1f} MB a minute more; registrations {2**15*LP['anchor'][0]/1e6/EPOCH:.2f} cores")
print(f"  anchor check alone {days(LP['anchor'][0], NAMES):.2f} core-days; classical labels for all names {days(us(35781), NAMES):.2f}")
print(f"  the same directory compacted, by Diffie-Hellman rotation alone: {days(ROT['GLS254'][0], NAMES+MONTH):.1f} and {days(ROT['GLS254'][1], NAMES+MONTH):.2f} core-days,"
      f" {32*(NAMES+MONTH)/1e12:.2f} TB; lookup {3*SMALL+144} B")

print(f"LOOKUPS (tree proofs {BIG} and {SMALL} B; classical {BASE} B, or {3*SMALL+80} B monthly; absent name {BIG+80} B)")
def direct(F, n, preset="small", f=crtmask.price):
    l, d, y, kc, mults = SHAPE[F]; p = f(l+320*n, d, preset=preset, mults=(n+kc)*mults); return p.bytes + y*n, p.prove_ms, p.verify_ms
def leaner(F, n, tau, b):
    l, d, y, kc, mults = SHAPE[F]; l += 320*n; p = next(c for c in lean.candidates(l, d) if (c["tau"], c["b"]) == (tau, b))
    hi, lo = V.voleith(l, d, mults=(n+kc)*mults), V.voleith(l, d)
    return p["bytes"]+16+y*n, p["prove"]+hi.prove_ms-lo.prove_ms, p["verify"]+hi.verify_ms-lo.verify_ms
LK = {"ascon": direct("ascon", 3), "aes": direct("aes", 3), "ascon lean": leaner("ascon", 3, 9, 113), "aes lean": leaner("aes", 3, 10, 115)}
for k, line in (("ascon", "lookup ascon"), ("aes", "lookup aes"), ("ascon lean", "lean ascon (9, 113)"), ("aes lean", "lean aes (10, 115)")):
    assert re.search(rf"(?m)^{re.escape(line)}: three labels \[?\(True, {LK[k][0]}\)", OUT)
LK.update({"ascon fast": direct("ascon", 3, "fast"), "ascon lean fast": leaner("ascon", 3, 13, 116), "ascon lean slow": leaner("ascon", 3, 7, 111),
           "ascon stock": direct("ascon", 3, f=V.best), "aes stock": direct("aes", 3, f=V.best)})
for name, (b, p, v) in LK.items(): print(f"  {name:16} evidence {b}, lookup {b+3*BIG} = {(b+3*BIG)/BASE:.2f}x, {p:.1f} / {v:.1f} ms")
print("  bytes of a leaf's commitment that the count for AES trees needs, against the 17 priced:",
      {shape: next(c for c in range(17, 33) if trees.bound(*shape, c)[0] <= trees.ROOM) for shape in ((9, 113), (10, 115), (13, 116), (7, 111))})
FAST = ROT["Curve25519"][0]/ROT["GLS254"][0]; lo, hi = LK["ascon"][1]/0.24, LK["aes"][1]/0.24
print(f"  server's time over ECVRF: {lo:.1f} to {hi:.1f} on Curve25519, {lo*FAST:.0f} to {hi*FAST:.0f} on GLS254; an absent name takes {direct('ascon', 1)[1]:.1f} ms against 0.1;"
      f" hashed trees add {22528*(3*H8-0.08)/1e3:.1f} ms")
print(f"  a serial SHAKE256 on the leaves' commitments, in place of eight lanes of SHAKE128, adds {22528*32*(T['shake256_long_byte']-T['shake128_x8']/168)/1e6:.1f} ms")
print("  added to published lookups:", {k: round((v-240+LK["ascon"][0])/v, 2) for k, v in dict(OPTIKS=4880, SEEMless=8400, WhatsApp=18300).items()})
for n in (3, 20, 30):
    b, p, _ = direct("ascon", n); print(f"  {n} labels: {b+n*BIG} B against {48+n*(32+BIG)}; for every name {days(p*1e3, NAMES):.0f} core-days against {days(100+48*n, NAMES):.0f} (batched ECVRF)")
one = direct("ascon", 1)[0]; ANCH = 3*SMALL + 56
print(f"  anchored {ANCH} B; no update this month {2*SMALL+56+56}; each older version {56+40+40+16+16+8}; absent name {one+SMALL} (lean {leaner('ascon', 1, 9, 112)[0]+SMALL}) against {80+SMALL};"
      f" with the anchor proved directly {3*SMALL+one+16}; its labels take {2*(2*H1+2*CALL)/1e3:.3f} / {(9*H1+8*CALL)/1e3:.3f} ms")
print(f"  absent name, lasting tree: Ascon {one+BIG}, AES {direct('aes', 1)[0]+BIG}")
print("  a direct proof of n labels:", *(f"{F} {2*direct(F, 1)[0]-direct(F, 2)[0]} + {direct(F, 2)[0]-direct(F, 1)[0]} n;" for F in SHAPE))
long = lambda n: crtmask.price(520+320*n, 9).bytes + 40*n
print(f"  136-bit Ascon keys: lookup {long(3)+3*BIG}, absent name {long(1)+BIG}; anchored {ANCH+2}, absent name {long(1)+SMALL}")
for name, b, key, label in (("d-symmetric's Ascon VRF, 136-bit key", 3464, 56, 1.5), ("the lattice VRF", 886, 323328, 1040)):      # us to evaluate, measured in those folders
    print(f"  pointers after {name}: {b+3*SMALL} B, absent {b+SMALL}, key {key} B; labels for all names {days(label, NAMES):.2g} core-days")
print(f"  the lattice VRF saves bytes from {math.ceil((323328-56)/(3464-886))} lookups a month")
slot, SNAP = (2+1/8)*H8, 48 + 32*37
print(f"  snapshot {SNAP+2*tree(MONTH)} B, absent {SNAP+tree(MONTH)}; {256*slot/1e3:.2f} / {38*H1/1e3:.2f} ms; {days(slot, 2**37):.2f} core-days, {2**35/1e9:.0f} GB; all numbering plans {days(slot, 52e12):.0f} core-days")

print("TOKENS, SMALL AUDITS AND LIMITS")
print(f"  cascade on Ascon: each generation adds {direct('ascon', 3)[0]-direct('ascon', 0)[0]+11*512//8} B to a lookup")
print(f"  a succinct proof of the auditor's hashing: {2*(lg((NAMES+MONTH)/RATE/EPOCH)+2):.0f} compressions an update")
print("  labels that can stay, at probability 2^-128:", next(M for M in range(1, 999) if 256 + M*lg(math.e*ENTRIES*2**-40/M) < -128)-1)
