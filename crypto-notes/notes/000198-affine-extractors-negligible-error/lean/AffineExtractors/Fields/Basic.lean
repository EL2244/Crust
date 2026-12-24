import AffineExtractors.Definitions

/-!
# Fields with `2 ^ n` elements
-/

noncomputable section

namespace AffineExtractors.BinaryField

variable {n : ℕ} (𝕃 : BinaryField n)

instance : CharP 𝕃 2 := charP_of_injective_algebraMap (algebraMap 𝔽₂ 𝕃).injective 2

/-- An element is written as its bits. -/
instance : Complexity.Coded 𝕃 := .comap 𝕃.ofBits.symm 𝕃.ofBits.symm.injective

theorem card_eq : Fintype.card 𝕃 = 2 ^ n := by simp [← Fintype.card_congr 𝕃.ofBits.toEquiv]

theorem finrank_eq : Module.finrank 𝔽₂ 𝕃 = n := by simp [← 𝕃.ofBits.finrank_eq]

include 𝕃 in
theorem pos : 0 < n := 𝕃.finrank_eq ▸ Module.finrank_pos

end AffineExtractors.BinaryField
