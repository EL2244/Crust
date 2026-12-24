import PlantedXor.Variants.Monotonicity
import PlantedXor.Variants.SearchToDecision
import PlantedXor.Variants.WithoutAdvice

/-! # Sufficient conditions for the assumption (Corollary 9.4)

Each of them follows from one or two parts of Lemma 9.3. -/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Asymptotics

namespace Variants
variable {δ α : ℝ}

/-- It suffices that the decision problem is hard for all large `M`, with strings of at least `M ^ δ` bits. -/
theorem assumption_of_decision (pos : 0 < δ)
    (h : ∀ j : ℕ, ∀ᶠ M : ℕ in atTop, ∃ L t : ℕ, ⌊(M : ℝ) ^ δ⌋₊ ≤ L ∧ t ≤ (M : ℝ) ^ α ∧
      DecisionHard L M t (M ^ j) (1 / (M : ℝ) ^ j)) : Assumption δ α := fun j =>
  ((tendsto_tableSize pos).eventually (h j)).mono fun w ⟨_, t, long, few, hard⟩ =>
    ⟨t, few, hard.shorter ((Nat.le_floor (two_pow_le_rpow pos w)).trans long)⟩

/-- The same for the homogeneous problem. -/
theorem assumption_of_zeroSum (pos : 0 < δ) (small : α ≤ 1)
    (h : ∀ j : ℕ, ∀ᶠ M : ℕ in atTop, ∃ L t : ℕ, ⌊(M : ℝ) ^ δ⌋₊ ≤ L ∧ 0 < t ∧ t ≤ (M : ℝ) ^ α ∧
      Pseudorandom (zeroSum L M t) (M ^ j) (1 / (M ^ j : ℕ))) : Assumption δ α := by
  refine assumption_of_decision pos fun j => ?_
  filter_upwards [h (j + 1), eventually_ge_atTop 3] with M ⟨L, t, long, nonzero, few, hard⟩ three
  refine ⟨L, t, long, few, Indist.mono (decisionHard_of_zeroSum hard nonzero (le_of_le_rpow small (by omega) few))
    (Nat.pow_le_pow_right (by omega) j.le_succ) ?_⟩
  push_cast [pow_succ]
  field_simp
  exact mod_cast three

theorem eventually_of_isTheta_log {t : ℕ → ℕ} (pos : 0 < α) (h : (fun M => (t M : ℝ)) =Θ[atTop] fun M => Real.log M) :
    ∀ᶠ M : ℕ in atTop, 0 < t M ∧ t M ≤ (M : ℝ) ^ α := by
  have few := h.trans_isLittleO (isLittleO_log_rpow_atTop pos).natCast_atTop
  filter_upwards [few.eventuallyLE, h.eq_zero_iff, eventually_ge_atTop 2] with M few zero two
  have nonzero : (t M : ℝ) ≠ 0 := zero.not.2 (Real.log_pos (mod_cast two)).ne'
  exact ⟨Nat.pos_of_ne_zero (mod_cast nonzero), by simpa [Real.abs_rpow_of_nonneg] using few⟩

theorem assumption_of_search (pos : 0 < δ) (lt : δ < 1) (small : α ≤ 1) {t : ℕ → ℕ}
    (few : ∀ᶠ M in atTop, t M ≤ (M : ℝ) ^ α) (hard : Polynomially fun M => SearchHard ⌊(M : ℝ) ^ δ⌋₊ M (t M)) :
    Assumption δ α := by
  obtain ⟨C, reduction⟩ := search_to_decision
  refine assumption_of_decision pos fun j => ?_
  have size : ∀ᶠ M : ℕ in atTop, M ^ j + ⌊(M : ℝ) ^ δ⌋₊ * M ≤ M ^ (j + 3) := by growth
  filter_upwards [few, size, hard (j + 3 + (j + 1) * C), eventually_ge_atTop 2] with M few size hard two
  have one : 1 ≤ M := by omega
  refine ⟨_, t M, le_rfl, few, ?_⟩
  rw [← Nat.cast_pow]
  refine reduction _ M (t M) (M ^ j) (M ^ j) two (le_of_le_rpow small one few) (Nat.one_le_pow _ _ one)
    (Unpredictable.mono hard ((Nat.mul_le_mul_right _ size).trans_eq (by ring)) ?_)
  push_cast
  rw [← pow_succ', ← pow_mul]
  exact one_div_pow_le_one_div_pow_of_le (mod_cast one) (Nat.le_add_left _ _)

theorem assumption_of_rate_one_half (pos : 0 < α) (small : α ≤ δ) (lt : δ < 1) {t : ℕ → ℕ}
    (few : ∀ᶠ L in atTop, t L ≤ (L : ℝ) ^ (α / δ)) (hard : Polynomially fun L => DecisionHard L (2 * L) (t L)) :
    Assumption δ α := by
  have hδ := pos.trans_le small
  have grows : Tendsto (2 ^ · : ℕ → ℕ) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨D, hD⟩ := exists_nat_ge δ⁻¹
  intro j
  filter_upwards [grows.eventually few, grows.eventually (hard (D * j)), eventually_ge_atTop 1] with w few hard long
  have strings : tableSize δ w ^ j ≤ (2 ^ w) ^ (D * j) := by
    rw [pow_mul, ← pow_mul 2]
    refine Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos (Nat.ceil_le.2 ?_)) j
    grw [Nat.cast_mul, div_eq_mul_inv, hD]
  have weight := le_of_le_rpow ((div_le_one hδ).2 small) Nat.one_le_two_pow few
  refine ⟨t (2 ^ w), ?_,
    Indist.mono (DecisionHard.larger (k := 0) hard (by omega) le_rfl (two_mul_le_tableSize hδ lt long)) strings ?_⟩
  · grw [few, two_pow_le_rpow hδ w, ← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hδ.ne']
  · rw [← Nat.cast_pow]
    exact one_div_natCast_le (Nat.pow_pos (Nat.two_pow_pos _)) strings

end Variants

open Variants in
/-- **Corollary 9.4** and the remark after it. -/
theorem sufficient_conditions : SufficientConditions := by
  intro δ α hα half lt
  have hδ : 0 < δ := by linarith
  have small : α ≤ 1 := by linarith
  refine ⟨fun δ' t le log hard => ?_, fun hard => ?_, fun _ => assumption_of_search hδ lt small,
    fun _ => assumption_of_rate_one_half hα (by linarith) lt, fun δ' le _ ⟨x, eq⟩ => ?_⟩
  · refine assumption_of_zeroSum hδ small fun j => ?_
    filter_upwards [eventually_of_isTheta_log hα log, hard j, eventually_ge_atTop 1] with M weight hard one
    exact ⟨_, t M, floor_rpow_le le one, weight.1, weight.2, hard⟩
  · refine assumption_of_zeroSum hδ small fun j => ?_
    obtain ⟨k, nonzero, hard⟩ := hard j
    have few : ∀ᶠ M : ℕ in atTop, k ≤ (M : ℝ) ^ α := by growth
    filter_upwards [few, hard] with M few hard
    exact ⟨_, k, le_rfl, nonzero, few, hard⟩
  · lift x to ℚ≥0 using Rat.cast_nonneg.1 (eq ▸ hδ).le
    exact uniformAssumption_of_zeroSum (x := x.num) (y := x.den) (by rw [eq, Rat.cast_nnratCast, NNRat.cast_def]) hδ lt le hα

end PlantedXor
