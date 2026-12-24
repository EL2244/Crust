import AlekhnovichSize.LinearTests
import AlekhnovichSize.Background.Sparse
import Shared.Cryptography.Noise.Alekhnovich
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Logb

/-!
# The hypotheses of Theorem C.1 can be met

Take the length `n = 4m²`, a code whose parity checks all have weight above `n / 10`, and `m` errors on average for each party.
The hypotheses then hold with `σ = 1` and `τ = m / 10`. So the square in the theorem is the right order.
-/

noncomputable section
namespace AlekhnovichSize.LinearTests
open Complexity Cryptography Filter Finset Matrix Real

variable {k m n : ℕ}

/-- A uniform word is seldom close to the code. So if only light words have a large bias, then there is seldom a good test on the
ciphertext. -/
theorem ex_bestTest_le (G : Matrix (Fin k) (Fin n) F2) {Q : Law (Str n)} {β : ℝ}
    (heavy : ∀ a, n < 10 * hammingNorm a → |Q.bias a| ≤ β) :
    (unif _).ex (bestTest (LinearMap.range G.vecMulLinear) Q) ≤ β ^ 2 + 2 ^ k * (2 ^ (0.469 * n : ℝ) / 2 ^ n) := by
  have close : ((unif (Str n)).pr fun u => ∃ z, 10 * hammingNorm (u + z ᵥ* G) ≤ n) ≤ 2 ^ k * (2 ^ (0.469 * n : ℝ) / 2 ^ n) := by
    refine (Law.pr_exists_le_card_mul_const _ (p := 2 ^ (0.469 * n : ℝ) / 2 ^ n) fun z => ?_).trans (by simp)
    rw [pr_unif_comp (law_add_right (z ᵥ* G)) fun u : Str n => 10 * hammingNorm u ≤ n, pr_unif, card_str]
    push_cast
    exact div_le_div_of_nonneg_right (card_light_le n) (by positivity)
  refine le_trans (Law.ex_le_add_pr _ (sq_nonneg β)
    (fun _ => ciSup_le fun _ => (sq_le_one_iff_abs_le_one _).2 (Q.abs_bias_le_one _)) fun u far => ciSup_le ?_)
    (add_le_add le_rfl close)
  rintro ⟨_, z, rfl⟩
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (heavy _ (not_le.1 fun light => far ⟨z, light⟩)) 2

private theorem abs_bias_le (large : (100 : ℝ) ≤ m) (a : Str (4 * m ^ 2)) (heavy : 4 * m ^ 2 < 10 * hammingNorm a) :
    |(bernoulliBits (Fin (4 * m ^ 2)) (1 / (4 * m))).bias a| ≤ 2 ^ (-(m / 5 : ℝ)) := by
  have m0 : (0 : ℝ) < m := by linarith
  have rate : (1 / (4 * m) : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le four_pos (by linarith)
  have weight : 4 * (m : ℝ) ^ 2 < 10 * hammingNorm a := mod_cast heavy
  have errors : (m / 5 : ℝ) ≤ 2 * (1 / (4 * m)) * hammingNorm a := by field_simp; linarith
  rw [bias_bernoulli (by positivity) (by linarith), abs_of_nonneg (pow_nonneg (by linarith) _), rpow_def_of_pos two_pos]
  refine (one_sub_pow_le_exp_neg_mul (by linarith) _).trans (exp_le_exp.2 ?_)
  linarith [mul_le_mul_of_nonneg_left log_two_lt_one.le m0.le]

/-- The three hypotheses of Theorem C.1, at the length `4m²`, with `P = Q`, `σ = 1` and `τ = m / 10`. -/
theorem quadratic_length_suffices (large : 100 ≤ m) :
    ∃ (r : ℕ) (C : Submodule F2 (Str (4 * m ^ 2))) (P : Law (Str (4 * m ^ 2))), Module.finrank F2 C + r = 4 * m ^ 2 ∧ 0 < r ∧
      (1 / 2) ^ 2 ≤ (P.ex fun e => P.bias e ^ 2) ∧
      (∀ a ∈ C.perp, a ≠ 0 → |P.bias a| ≤ 2 ^ (-(m / 10 : ℝ))) ∧
      ((unif (Str (4 * m ^ 2))).ex fun u => ⨆ x : C, P.bias (u + x.val) ^ 2) ≤ 2 ^ (-2 * (m / 10 : ℝ)) := by
  have m1 : (100 : ℝ) ≤ m := mod_cast large
  have m0 : (0 : ℝ) < m := by linarith
  have square : 100 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  obtain ⟨G, -, distance⟩ := Law.exists_not_of_pr_lt_one _ ((pr_light_codeword_le (2 * m ^ 2) (4 * m ^ 2)).trans_lt (by
    rw [div_lt_one (by positivity), ← rpow_natCast 2]
    exact rpow_lt_rpow_of_exponent_lt one_lt_two (by push_cast; linarith)))
  have p0 : (0 : ℝ) ≤ 1 / (4 * m) := by positivity
  have p1 : (1 / (4 * m) : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le four_pos (by linarith)
  let C : Submodule F2 (Str (4 * m ^ 2)) := LinearMap.range G.vecMulLinear
  have dim : Module.finrank F2 C ≤ 2 * m ^ 2 := (LinearMap.finrank_range_le _).trans (by simp)
  have pos : 0 < m ^ 2 := Nat.pow_pos (by omega)
  refine ⟨4 * m ^ 2 - Module.finrank F2 C, C, bernoulliBits _ (1 / (4 * m)), by omega, by omega, ?decrypts, ?key, ?ciphertext⟩
  case decrypts =>
    refine le_trans (pow_le_pow_left₀ (by norm_num) ?_ 2) (Law.jensen_even_pow _ _ even_two)
    refine le_trans ?_ (Alekhnovich.bias_innerProduct (n := 4 * m ^ 2) p0 (by linarith)).ge
    exact le_trans (le_of_eq (by push_cast; field_simp; ring)) (one_sub_mul_le_one_sub_pow (by nlinarith) _)
  case key =>
    refine fun a check ne => (abs_bias_le m1 a (not_le.1 fun light => distance ⟨a, ne, light, funext fun i => ?_⟩)).trans
      (rpow_le_rpow_of_exponent_le one_le_two (by linarith))
    have : (Pi.single i 1 ᵥ* G) ⬝ᵥ a = 0 := Submodule.mem_perp.1 check _ ⟨Pi.single i 1, rfl⟩
    rwa [← dotProduct_mulVec, single_one_dotProduct] at this
  case ciphertext =>
    refine (ex_bestTest_le G (abs_bias_le m1)).trans ?_
    rw [← rpow_mul_natCast zero_le_two, ← rpow_natCast 2 (2 * m ^ 2), ← rpow_natCast 2 (4 * m ^ 2), ← rpow_sub two_pos,
      ← rpow_add two_pos, ← add_halves (2 ^ (-2 * (m / 10 : ℝ)) : ℝ), ← rpow_sub_one two_ne_zero]
    exact add_le_add (rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith))
      (rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith))

end AlekhnovichSize.LinearTests
