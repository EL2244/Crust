import Witness.Vectors

namespace HashToGroup.Vectors
open Standards Sp800186

theorem fourthRoot_521 : ∀ row ∈ fourthRoot521, fourthRoots P521.toCurve 66 row := by
  simp only [fourthRoot521, List.forall_mem_cons]; and_intros <;> decide +kernel

end HashToGroup.Vectors
