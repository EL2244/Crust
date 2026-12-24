import Witness.Vectors

namespace HashToGroup.Vectors
open Standards Sp800186

theorem forms_521 : ∀ row ∈ derive521, forms P521.toCurve row := by
  simp only [derive521, List.forall_mem_cons]; and_intros <;> decide +kernel

end HashToGroup.Vectors
