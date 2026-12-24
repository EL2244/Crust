import Spec.Sums

/-! # The maps with the inversion inside the power

The functions `almost` of code/reference/fourth_root.py and `sixth_root_almost` of code/reference/baselines.py. -/
namespace HashToGroup
open Standards
open Rfc9380 (CMOV)

variable {p : Nat} [NeZero p] (E : Weierstrass (GF p))

/-- The identity if u = 0, s² = 1, s² + 14 s + 1 = 0 or the two points are equal; else their sum. -/
def FourthRoot.ALMOST : GF p × GF p → Option (GF p × GF p)
  | (u, v) =>
    let s := g E (X0 E + ETA E * u ^ 2) * CMOV v 1 (v = 0) ^ 2
    let (P1, P2) := points E (u, v)
    if u * (s ^ 2 - 1) * (s ^ 2 + 14 * s + 1) = 0 ∨ affine P1 = affine P2 then none else E.add (affine P1) (affine P2)

/-- The identity if the two points are equal; else their sum. -/
def SixthRoot.ALMOST : GF p × GF p → Option (GF p × GF p)
  | (t, u) =>
    let P := ICART E (3 * CMOV t 1 (t = 0))
    let Q := affine (TOTAL E u)
    if P = Q then none else E.add P Q

end HashToGroup
