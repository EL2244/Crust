import OneHardCode.Definitions
import OneHardCode.WorstCase.Parameters

/-!
# From a worst-case code to a very hard code

This is the paper's Section 20. It does not use the four steps.

1. If no distribution of matrices has pseudorandom syndromes, then by the minimax theorem one random circuit distinguishes the
   syndromes of every matrix (`Distinguisher`).
2. That circuit predicts most of any list of parities of the error from a few of them. Its probability of success is exponentially
   small, but the exponent is as small as we like (`XorLemma`, `Predictor`).
3. Wrong predictions mark the errors (`Trial`). With added noise and erasures, this works for almost every error (`Erasures`).
4. So Prange's guess succeeds far more often than by chance, and this decodes every code of linear distance (`Decoder`).
-/

namespace OneHardCode
open Filter WorstCase

/-- **Theorem 1.2.** -/
theorem veryHardCode_of_worstCase {a γ c C : ℝ} (a0 : 0 < a) (a1 : a < 1) (γ0 : 0 < γ) (c0 : 0 < c)
    (hard : ∀ᶠ n : ℕ in atTop,
      WorstCaseCodeIsHard n (γ * n) ((n : ℝ) ^ (a - 1)) ⌊(2 : ℝ) ^ (c * (n : ℝ) ^ a)⌋₊ ((n : ℝ) ^ (-C))) :
    VeryHardCodeExists a := by
  obtain ⟨δ, δ0, δ1, decoder⟩ := decoder_of_predictor a0 a1 γ0 c0 C
  obtain ⟨c', pos, either⟩ := code_or_predictor a0 a1 δ0 δ1
  refine ⟨c', 12, pos, ?_⟩
  filter_upwards [hard, decoder, either] with n hard decoder either
  exact either.resolve_right fun predictor => decoder predictor hard

end OneHardCode
