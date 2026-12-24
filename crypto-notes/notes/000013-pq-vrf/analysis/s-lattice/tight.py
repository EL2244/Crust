"""The lattice VRF's set with 2^-128 a request, run on the design's reference with k of rank 44 and 160-bit sampling."""
import sys, random, numpy as np
sys.dont_write_bytecode = True; sys.path.insert(0, "../../designs/d-lattice"); import ref
p = ref.VRF(**ref.TIGHT); sizes, tries, ok, bad = [], [], 0, 0; rng = random.Random(1)
for i in range(60):
    if i % 10 == 0: sk, pk = p.keygen(rng.randbytes(32))
    x = rng.randbytes(8); pf = p.prove(sk, x); sizes.append(len(pf)); tries.append(len(p.log) + 1); ok += p.verify(pk, x, pf) == p.evaluate(sk, x); bad += p.verify(pk, x + b"!", pf) is not None
print(f"{ok} of 60 verified, {bad} on another input; mean {np.mean(sizes):.1f} B; key {len(pk)} B; {np.mean(tries):.2f} attempts; table of {len(p.Gz)} entries; longest proof {p.body + p.nmax} B"); assert ok == 60 and bad == 0
