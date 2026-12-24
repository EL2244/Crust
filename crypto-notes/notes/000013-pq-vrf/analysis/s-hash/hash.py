"""A thief who strikes just after a signature, against d-hash's ref.py. It tries every stolen key with every clock value that it has seen."""
import sys, os, copy, random; sys.dont_write_bytecode = True; sys.path.insert(0, (str(__import__("pathlib").Path(__file__).resolve().parents[2]) + "/designs/d-hash"))
from ref import *
random.seed(1); os.urandom = random.Random(1).randbytes; base = Signer(1024, 8, 4096); ok = lambda t, m, sig: signature_root(b"pk", base.rho, 1024, 8, t, m, sig, 4096) == base.tree.root
def forge(s, t, clocks):
    for key, seed, _ in s.keys:
        for c in clocks:
            ctr, d = least(b"pk", key, c, U(t) + b"other", 8192)
            if d and ok(t, b"other", c + U(ctr*8 + key % 8, 2) + values(s.rho, key, seed, 16, d) + s.tree.path(key)): return True
    return False
same = later = honest = 0; slots = [0, 1, 1022, 1023, 1024, 2047] + random.sample(range(3000), 34)
for t in slots:
    s = copy.deepcopy(base); s.advance(t); sig = s.sign(b"pk", t, b"block"); assert ok(t, b"block", sig); clocks = [c for *_, c in s.keys] + [sig[:16]]
    same += forge(s, t, clocks); later += forge(s, t + 1, clocks); s.advance(t + 1); honest += ok(t + 1, b"next", s.sign(b"pk", t + 1, b"next"))
print(f"of {len(slots)} slots: forged the same slot {same}; the next slot (control) {later}; the owner signs the next slot {honest}")
