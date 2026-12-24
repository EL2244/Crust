import Witness.Vectors

namespace HashToGroup.Vectors
open Standards Sp800186

theorem derive_521 : ∀ row ∈ derive521, derives P521.toCurve 66 row := by
  simp only [derive521, List.forall_mem_cons]; and_intros <;> decide +kernel

theorem thirdSlot_521 : ∀ row ∈ derive521, thirdSlot P521.toCurve row := by
  simp only [derive521, List.forall_mem_cons]; and_intros <;> decide +kernel

end HashToGroup.Vectors
