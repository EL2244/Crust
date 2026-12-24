import Witness.Vectors

namespace HashToGroup.Vectors
open Standards Sp800186

theorem try_521 : ∀ row ∈ try521, tries P521.toCurve row := by
  simp only [try521, List.forall_mem_cons]; and_intros <;> decide +kernel

theorem returns_521 : ∀ row ∈ try521, returns P521.toCurve 66 row := by
  simp only [try521, List.forall_mem_cons]; and_intros <;> decide +kernel

end HashToGroup.Vectors
