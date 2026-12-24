import OneInstance.Counting.Nondecreasing
import OneInstance.Solver.Solver

/-!
# The number of candidates
-/

namespace OneInstance

theorem Layout.card_paddings_le {P : Parameters} (K : Layout P) : (paddings K.pad P.η).card ≤ K.nP := by
  refine Finset.card_image_le.trans ((card_nondecreasing_le _ fun f h => by simpa using h).trans_eq ?_)
  rw [show P.η + 1 + K.pad - 1 = K.pad + P.η by omega, Nat.choose_symm_add, Layout.nP]

theorem nP₁ : layout₁.nP = 437989 := (Nat.choose_eq_descFactorial_div_factorial 139 3).trans (by decide +kernel)
theorem nP₂ : layout₂.nP = 7381 := (Nat.choose_eq_descFactorial_div_factorial 122 2).trans (by decide +kernel)
theorem nP₃ : layout₃.nP = 9453 := (Nat.choose_eq_descFactorial_div_factorial 138 2).trans (by decide +kernel)

theorem card_guesses_le (η : ℕ) : (guesses η).card ≤ 2 * η + 1 := Finset.card_image_le.trans (Finset.card_range _).le

end OneInstance
