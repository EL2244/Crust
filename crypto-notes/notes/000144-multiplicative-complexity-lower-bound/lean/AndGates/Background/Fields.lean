import AndGates.Definitions

/-! # The dimension, size and characteristic of a binary field -/

namespace AndGates.BinaryField

variable {n : ℕ} (L : BinaryField n)

instance : Fintype L := .ofEquiv _ L.ofBits.toEquiv

theorem finrank_eq : Module.finrank 𝔽₂ L = n := by simpa using L.ofBits.finrank_eq.symm

theorem card_eq : Fintype.card L = 2 ^ n := by simpa using (Fintype.card_congr L.ofBits.toEquiv).symm

instance : CharP L 2 := charP_of_injective_algebraMap (algebraMap 𝔽₂ L).injective 2

include L in
theorem pos : 0 < n := L.finrank_eq ▸ Module.finrank_pos

theorem nonempty (pos : 0 < n) : Nonempty (BinaryField n) :=
  ⟨{ carrier := GaloisField 2 n, ofBits := .ofFinrankEq _ _ (by simp [GaloisField.finrank 2 pos.ne']) }⟩

end AndGates.BinaryField
