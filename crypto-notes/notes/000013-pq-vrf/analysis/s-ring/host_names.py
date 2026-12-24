"""A lying host turns a ring proof into evidence of who made it, even if the device knows the true H(R). Uses the design's prover."""
import os; ROOT = os.path.dirname(os.path.abspath(__file__))+"/../.."
import sys; sys.dont_write_bytecode = True; sys.path.insert(0, ROOT+"/designs/d-ring")
from ref import *
random.seed(1); F, k, i, p = Ascon(), H(160, "secret"), 777, calc.table(10); pk, v = F.run(k, SCOPE); sizes = calc.selector(1024, p["d"])
ring = np.array([words(H(320, "other", j), 320) for j in range(1024)]); ring[i] = words(pk, 320)
digits = [1 << i//math.prod(sizes[:a]) % b for a, b in enumerate(sizes)]; P, stmt = Proof(p), (H(256, bytes(ring)), SCOPE, "m", v)
constant = lambda j: np.repeat(ring[j:j+1], 1024, 0)
device = through_host(constant(i), sizes, digits, ring[i], 0)          # for a constant table, all the host's coefficients are zero
pi = P.prove(stmt, lambda W: device(W, F.circuit(W, SCOPE, v, k)))
for j in (i, 5):
    ok = P.verify(stmt, lambda W: in_table(constant(j), sizes)(W, F.circuit(W, SCOPE, v, None)), pi); print("checks against member", j, ok); assert ok == (j == i)
