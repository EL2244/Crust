import Witness.Vectors

namespace HashToGroup.Vectors
open Standards Sp800186

theorem try_384 : ∀ row ∈ try384, tries P384.toCurve row := by
  simp only [try384, List.forall_mem_cons]; and_intros <;> decide +kernel

theorem returns_384 : ∀ row ∈ try384, returns P384.toCurve 48 row := by
  simp only [try384, List.forall_mem_cons]; and_intros <;> decide +kernel

end HashToGroup.Vectors
