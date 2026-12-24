import Vrf.Lattice.Exec.Keys
import Vrf.Lattice.Exec.Proof.Words
/-! # The hash that a parameter set runs -/
namespace Vrf.Lattice.Exec
/-- SHAKE128 for category 1, and SHAKE256 for the others. -/
def shakeAt (P : Params) : Hash := if P.cat = 1 then Shake.shake128 else Shake.shake256
end Vrf.Lattice.Exec
