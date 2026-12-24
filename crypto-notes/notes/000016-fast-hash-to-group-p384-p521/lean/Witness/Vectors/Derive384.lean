import Witness.Vectors

namespace HashToGroup.Vectors
open Standards Sp800186

theorem derive_384 : ∀ row ∈ derive384, derives P384.toCurve 48 row := by
  simp only [derive384, List.forall_mem_cons]; and_intros <;> decide +kernel

theorem thirdSlot_384 : ∀ row ∈ derive384, thirdSlot P384.toCurve row := by
  simp only [derive384, List.forall_mem_cons]; and_intros <;> decide +kernel

end HashToGroup.Vectors
