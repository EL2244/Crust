import Spec.InPower
import Witness.Vectors

namespace HashToGroup.Vectors
open Standards Sp800186

def almost {p : Nat} [NeZero p] (E : Curve (.prime p)) (L : Nat) : (Nat × Nat) × (Nat × Nat) → Bool
  | (X, out) => (input L X).any fun bytes => compress (FourthRoot.ALMOST E.weierstrass (halves L bytes)) = string out

theorem inPower_384 : ∀ row ∈ inPower384, almost P384.toCurve 48 row := by
  simp only [inPower384, List.forall_mem_cons]; and_intros <;> decide +kernel

theorem inPower_521 : ∀ row ∈ inPower521, almost P521.toCurve 66 row := by
  simp only [inPower521, List.forall_mem_cons]; and_intros <;> decide +kernel

end HashToGroup.Vectors
