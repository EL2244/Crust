import SparseSearchToDecision.Covers.Girth

/-!
# Covers that consist of a single tuple (Remark 9.4)

This is the only place where the two models lead to different bounds. A tuple of distinct positions is never a cover. If
positions may repeat, then a tuple can be a cover, but only with an even number of marked entries.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter Finset Function

variable {ι : Type} {n m k t j w : ℕ} {A : ι → Tuple n k}

theorem not_hasCover_single (pos : 0 < t) (distinct : ∀ i, Injective (A i)) : ¬HasCover t 1 1 A := by
  rintro ⟨I, ⟨-, marked, many, even⟩, lower, upper⟩
  obtain ⟨i, rfl⟩ := card_eq_one.1 (upper.antisymm lower)
  obtain ⟨e, he⟩ := card_pos.1 (pos.trans_le (many i (mem_singleton_self i)))
  have once : {e' ∈ marked i | A i e' = A i e} = {e} := by simp [(distinct i).eq_iff, filter_eq', he]
  simpa [once] using even (A i e)

/-- For a single tuple, `t` can be rounded up to an even number. -/
theorem HasCover.round_up (h : HasCover t 1 1 A) : HasCover (2 * ⌈(t : ℝ) / 2⌉₊) 1 1 A := by
  obtain ⟨I, ⟨nonempty, marked, many, even⟩, lower, upper⟩ := h
  refine ⟨I, ⟨nonempty, marked, ?_, even⟩, lower, upper⟩
  obtain ⟨i, rfl⟩ := card_eq_one.1 (upper.antisymm lower)
  obtain ⟨pairs, total⟩ : 2 ∣ #(marked i) := by
    rw [card_eq_sum_card_fiberwise (f := A i) (t := univ) fun _ _ => mem_univ _]
    exact dvd_sum fun v _ => even_iff_two_dvd.1 (by simpa using even v)
  simp only [mem_singleton, forall_eq, total] at many ⊢
  exact Nat.mul_le_mul_left 2 (Nat.ceil_le.2 (by linarith [show (t : ℝ) ≤ 2 * pairs from mod_cast many]))

theorem HasCover.le_arity (h : HasCover t j w A) : t ≤ k := by
  obtain ⟨I, ⟨⟨i, hi⟩, marked, many, -⟩, -⟩ := h
  simpa using (many i hi).trans (card_le_univ _)

theorem le_two_mul_ceil_half (t : ℕ) : t ≤ 2 * ⌈(t : ℝ) / 2⌉₊ := by
  have rounded : (t : ℝ) ≤ 2 * ⌈(t : ℝ) / 2⌉₊ := by linarith [Nat.le_ceil ((t : ℝ) / 2)]
  exact_mod_cast rounded

theorem pr_single_cover_distinct [NeZero n] (pos : 0 < t) (large : 2 * k ^ 2 ≤ n) :
    (Positions.distinct.hypergraph n m k).pr (HasCover t 1 1) = 0 :=
  Law.pr_eq_zero_iff.2 fun _ possible => not_hasCover_single pos (injective_of_possible large possible)

/-- In either model, some single tuple is a cover with probability `O(m / n ^ ⌈t / 2⌉)`. -/
theorem pr_single_cover_le [NeZero n] (model : Positions) (pos : 0 < t) (large : 2 * k ^ 2 ≤ n) :
    (model.hypergraph n m k).pr (HasCover t 1 1) ≤
      √(coverConstant k (2 * ⌈(t : ℝ) / 2⌉₊)) * (m / n ^ ⌈(t : ℝ) / 2⌉₊) := by
  have two : 2 ≤ 2 * ⌈(t : ℝ) / 2⌉₊ := by have := le_two_mul_ceil_half t; omega
  refine ((Law.pr_mono _ fun _ => HasCover.round_up).trans (pr_hasCover_le model two large 1 1)).trans_eq ?_
  rw [pow_one, coverRate, Nat.cast_one, one_pow, mul_one, pow_mul', ← div_pow,
    Real.sqrt_mul (coverConstant_nonneg _ _), Real.sqrt_sq (by positivity)]

/-! ## The bounds in part (a) of the theorems -/

/-- The bound `ε n` is at least `n ^ (2σ - t)`, and up to a constant it is at least the chance that some single tuple is
a cover. -/
def BoundsOverlap (model : Positions) (k t : ℕ) (σ : ℝ) (ε : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) [NeZero n], 2 * k ^ 2 ≤ n →
    (n : ℝ) ^ (2 * σ - t) ≤ ε n ∧ (model.hypergraph n (power n σ) k).pr (HasCover t 1 1) ≤ C * ε n

theorem boundsOverlap_distinct (k : ℕ) (pos : 0 < t) (σ : ℝ) : BoundsOverlap .distinct k t σ fun n => n ^ (2 * σ - t) :=
  ⟨0, fun _ _ large => ⟨le_rfl, by rw [pr_single_cover_distinct pos large, zero_mul]⟩⟩

theorem boundsOverlap_repetitions (k : ℕ) (pos : 0 < t) (σ : ℝ) :
    BoundsOverlap .repetitions k t σ fun n => n ^ (2 * σ - t) + n ^ (σ - ⌈(t : ℝ) / 2⌉₊) := by
  refine ⟨√(coverConstant k (2 * ⌈(t : ℝ) / 2⌉₊)), fun n _ large => ?_⟩
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  refine ⟨le_add_of_nonneg_right (Real.rpow_nonneg n_pos.le _), (pr_single_cover_le _ pos large).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (Real.rpow_nonneg n_pos.le _) ?_) (Real.sqrt_nonneg _)
  rw [Real.rpow_sub n_pos, Real.rpow_natCast]
  exact div_le_div_of_nonneg_right (power_le n σ) (pow_nonneg n_pos.le _)

/-- For sparse LPN with odd `k`, a single tuple is never a cover. -/
theorem boundsOverlap_parity (pos : 0 < k) (σ : ℝ) :
    BoundsOverlap .repetitions k k σ fun n => n ^ (2 * σ - k) + if Even k then (n : ℝ) ^ (σ - k / 2) else 0 := by
  by_cases even : Even k
  · have half : (⌈(k : ℝ) / 2⌉₊ : ℝ) = k / 2 := by
      obtain ⟨j, rfl⟩ := even
      rw [Nat.cast_add, add_self_div_two, Nat.ceil_natCast]
    simpa only [ite_eq_left even, half] using boundsOverlap_repetitions k pos σ
  · refine ⟨0, fun n _ _ => ⟨by simp [even], ?_⟩⟩
    rw [zero_mul, Law.pr_eq_zero _ fun A cover => even ?_]
    exact even_iff_two_dvd.2 ⟨_, (le_two_mul_ceil_half k).antisymm cover.round_up.le_arity⟩

end SparseSearchToDecision
