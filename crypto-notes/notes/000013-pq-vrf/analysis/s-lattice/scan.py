"""The lattice VRF's term for each request, against the rank of k and the reduction's modulus."""
import sys; sys.dont_write_bytecode = True; sys.path.insert(0, "../../designs/d-lattice")
from model import *
M = load()["1"]
for rank, rho, places in (36, 180, 200), (44, 220, 224):
    P = dict(M, ranks=[3, 4, 9, rank], rho=rho, places=places); o = derive(P); I = instances(P)
    print(rank, rho, f"fragile {o.fragile(rho, o.noise(rho)):.2f} proof {o.proof:.2f} key {o.pk} attempts {o.attempts:.2f} proved {o.proved:.3f} gap {o.gap:.1f} bad {o.bad:.0f} samples {o.samples(rho)}", {k: (v[3].beta, round(v[3].margin(1), 1)) for k, v in I.items()}, flush=True)
