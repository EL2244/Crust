import TwoSource.Statements
import TwoSource.Time

/-!
# The main theorems

In each of them the size parameter `s` is a fixed root of the min-entropy, so that the power of `s` that the
construction uses up is a small part of the min-entropy.
-/

noncomputable section

namespace TwoSource

open Complexity Filter Real

/-- The extractor of Theorems 1.1 and 7.1, for the min-entropies `k` and `k'`. -/
def mainExt {n n' : ℕ} (k k' : ℕ) (x : BitString n) (y : BitString n') : BitString (9 * k / 10) :=
  twoExt ((c₃ + 2).nthRoot k') (9 * k / 10) x y

/-- If `s` is the root of order `c + 2` of `k`, then `s ^ c` is well below `k`. -/
theorem root_pow_small {c k s : ℕ} (root : (c + 2).nthRoot k = s) (large : Large s) :
    s * s ^ c ≤ k ∧ s ^ c + s ≤ k := by
  have total : s ^ (c + 2) ≤ k := root ▸ Nat.pow_nthRoot_le (.inl (by omega))
  have := large.absorb (c + 1) (c + 2) (by omega)
  have := large.absorb c (c + 1) (by omega)
  have := large.le_pow (c + 1) (by omega)
  rw [← pow_succ']
  omega

theorem isExtractor_mainExt : ∃ (C c : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c ∧
    ∀ n n' k k' : ℕ, n₀ ≤ n' → logb 2 n ^ C ≤ k' → threshold C n' ≤ k' → k' ≤ n' → k' ≤ k →
      IsExtractor (mainExt k k' : BitString n → BitString n' → _) k k' (2 ^ (-(k' : ℝ) ^ c)) := by
  obtain ⟨C, c, n₀, hC, hc, root⟩ := root_suits C₂ (a := c₃ + 2) (by omega)
  refine ⟨C, c, n₀, hC, hc, fun n n' k k' hn polylog above hk' hk X Y hX hY => ?_⟩
  obtain ⟨suits, error⟩ := root n n' k' hn polylog above hk'
  obtain ⟨first, second⟩ := root_pow_small rfl suits.large
  have := (Nat.mul_le_mul_right _ suits.large.le).trans first
  exact (isExtractor_twoExt suits (by omega) second X Y hX hY).mono (error_le error)

/-- **Theorem 7.1.** -/
theorem unbalanced_extractor : UnbalancedExtractor := by
  obtain ⟨C, c, n₀, hC, hc, works⟩ := isExtractor_mainExt
  refine ⟨C, c, n₀, fun _ _ k k' => mainExt k k', hC, hc, PTime.polyTime ?_,
    fun n n' k k' hn polylog above hk' hk _ => works n n' k k' hn polylog above hk' hk⟩
  dsimp only [mainExt]
  ptime

/-- **Theorem 1.1.** -/
theorem extractor : Extractor := by
  obtain ⟨C, c, n₀, hC, hc, works⟩ := isExtractor_mainExt
  refine ⟨C, c, n₀ + 2, fun _ k => mainExt k k, hC, hc, PTime.polyTime ?_, fun n k hn above hk =>
    works n n k k (by omega) ((logb_rpow_le_threshold hC.le (by omega)).trans above) above hk le_rfl⟩
  dsimp only [mainExt]
  ptime

/-- **Theorem 1.2.** -/
theorem non_malleable_extractor : NonMalleableExtractor := by
  obtain ⟨C, c, n₀, hC, hc, root⟩ := root_suits C₂ (a := c₄ + 2) (by omega)
  refine ⟨C, c, n₀ + 2, fun _ k τ => nmExt ((c₄ + 2).nthRoot k) (k / (τ + 3)), hC, hc,
    PTime.polyTime (by dsimp only; ptime), fun n k τ hn above hk hτ X Y hX hY f g moved => ?_⟩
  obtain ⟨suits, error⟩ := root n n k (by omega) ((logb_rpow_le_threshold hC.le (by omega)).trans above) above hk
  obtain ⟨first, second⟩ := root_pow_small rfl suits.large
  dsimp only
  generalize (c₄ + 2).nthRoot k = s at *
  have few : τ + 3 ≤ s := by exact_mod_cast (by linarith : (τ + 3 : ℝ) ≤ s)
  -- The construction uses up less min-entropy than the length of one more output.
  have overhead : s ^ c₄ ≤ k / (τ + 3) :=
    (Nat.le_div_iff_mul_le (by omega)).2 ((mul_comm _ _).trans_le ((Nat.mul_le_mul_right _ few).trans first))
  exact (isNonMalleable_nmExt suits (by omega) (by linarith [Nat.mul_div_le k (τ + 3)]) second
    X Y hX hY f g moved).mono (error_le error)

/-- **Negligible error at min-entropy `n ^ o(1)`.** -/
theorem negligible_error : NegligibleError := by
  obtain ⟨C, c, n₀, Ext, hC, hc, fast, works⟩ := extractor
  refine ⟨threshold (max C (2 / c)), fun n => if n₀ ≤ n then 2 ^ (-threshold 2 n) else 1, Ext,
    fun δ => threshold_le_rpow (lt_max_of_lt_left hC),
    negligible_of_threshold ((eventually_ge_atTop n₀).mono fun n hn => ite_eq_left hn), fast,
    fun n k above hk X Y hX hY => ?_⟩
  dsimp only
  split_ifs with hn
  · refine (works n k hn ((threshold_mono (le_max_left _ _)).trans above) hk X Y hX hY).mono
      (rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_))
    calc threshold 2 n = threshold (2 / c) n ^ c := by rw [threshold_rpow, div_mul_cancel₀ _ hc.ne']
      _ ≤ (k : ℝ) ^ c := rpow_le_rpow threshold_pos.le ((threshold_mono (le_max_right _ _)).trans above) hc.le
  · exact Law.uniformGiven_one _ _ _

end TwoSource
