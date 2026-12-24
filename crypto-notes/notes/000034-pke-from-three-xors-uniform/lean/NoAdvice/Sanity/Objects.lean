import NoAdvice.General.Constants
import NoAdvice.Method.Advantage

/-! # Tests of the working notions

The general theorem quantifies over tests and over trees. There are some. -/

namespace NoAdvice
open Pke Pke.Schemes Pke.IndependentFactors Unif

theorem exists_tests_and_trees : Nonempty Test ∧ ∀ m, Nonempty (Base Sig.ka m) := by
  refine ⟨⟨⟨fun _ => true, .const _⟩⟩, fun m => ?_⟩
  obtain ⟨E, -, h⟩ := exists_constants m 0
  obtain ⟨j, h⟩ := h 0 0
  obtain ⟨K, -⟩ := h (j + 2) (by omega) 2 le_rfl (Nat.pow_le_pow_right two_pos (by omega)) 0 (Nat.zero_le _)
  exact ⟨K.base le_rfl⟩

end NoAdvice
