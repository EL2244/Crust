import TriangleKeys.Appendix
import TriangleKeys.Products.Field
import TriangleKeys.Products.Omega
import TriangleKeys.Products.Recursion

/-!
# Matrix products in a model

`Multiplies m a b c w` says that every product of shape `(a, b, c)` costs `Õ(n ^ w)`. Such bounds have three sources:
`Multiplies.square` from `ω`, `Multiplies.flat` from `ω'`, and `Multiplies.of_bilinear` from `ω(a, b, c)`. Then
`Multiplies.cut` passes to a larger shape, and `Multiplies.field` gives the algorithm over `𝕂` that the parties and the
reduction call.
-/

namespace TriangleKeys

/-- **Inequality (2.2).** The flat product splits into `s` square products of side `√s`. -/
theorem ω'_le (m : Model) : ω' m ≤ 1 + ω m / 2 := le_of_forall_gt_imp_ge_of_dense fun w lt => by
  obtain ⟨v, above, below⟩ := exists_between (show 1 / 2 * ω m < w - 1 by linarith)
  have half : (1 / 2 : ℝ) ≤ 1 := by norm_num
  exact ((Multiplies.square (by norm_num) above).cut le_rfl half half (by linarith)).ω'_le

/-- The exponents of a model allow algorithms of every kind, and among them the bilinear ones. -/
theorem ω_le_bilinearExponent (m : Model) : ω m ≤ bilinearExponent 1 1 1 :=
  le_of_forall_gt_imp_ge_of_dense fun _ lt => (Multiplies.of_bilinear one_pos one_pos one_pos lt).ω_le

theorem ω'_le_bilinearExponent (m : Model) : ω' m ≤ bilinearExponent (1 / 2) 1 1 :=
  le_of_forall_gt_imp_ge_of_dense fun _ lt => (Multiplies.of_bilinear (by norm_num) one_pos one_pos lt).ω'_le

theorem ω_lt (m : Model) : ω m < 2.376 := by linarith [ω_le_bilinearExponent m, rectangular_products.1]

theorem exponents_of_products : ExponentsOfProducts := fun m => by
  rw [← bilinearExponent_one, bilinearExponent_swap, show (0.5 : ℝ) = 1 / 2 by norm_num]
  exact ⟨two_le_ω' m, ω'_le m, ω'_le_bilinearExponent m, ω_le_bilinearExponent m, by linarith [rectangular_products.1]⟩

end TriangleKeys
