import Witness.Vectors

namespace HashToGroup.Vectors
open Standards Sp800186

theorem fourthRoot_384 : ∀ row ∈ fourthRoot384, fourthRoots P384.toCurve 48 row := by
  simp only [fourthRoot384, List.forall_mem_cons]; and_intros <;> decide +kernel

end HashToGroup.Vectors
