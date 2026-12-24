import Witness.Vectors

namespace HashToGroup.Vectors
open Standards Sp800186

theorem forms_384 : ∀ row ∈ derive384, forms P384.toCurve row := by
  simp only [derive384, List.forall_mem_cons]; and_intros <;> decide +kernel

end HashToGroup.Vectors
