import FunctionInversion.Selection.Process

/-!
# Choosing many truncated runs

This is Section 6, where the proof gains its logarithm. The process selects `Ω(η (n / L) ln P)` points, none of them
read by a truncated run of an earlier round, although `n / L` whole runs might read everything.

Every weight has expectation 1, so the rate of selection stays steady for as long as most of the weight is not frozen.
Because truncated runs make few triangles, the weights along a truncated run stay nearly uncorrelated (Step 1). So the
weight collects on a few points only slowly (Step 2).
-/

noncomputable section
namespace FunctionInversion
open Finset Real

variable [Parameters] [Setting] {f : U → Y} {r : ℕ}

/-- **Lemma 6.3(b).** A trial with a nonzero entry has selected its candidate, which no earlier round has covered. -/
theorem selected_not_covered {Z : List Round} {e : Location} {τ : Trial}
    (hτ : τ ∈ (drawTrial f (usable f Z) e).support) (selects : τ.entry ≠ 0) :
    ∃ u, candidate f e τ.step = some u ∧ τ.entry = ℓ f u ∧ ¬Covered Z f u := by
  obtain ⟨u, isCandidate, length, positive⟩ := exists_selected hτ selects
  exact ⟨u, isCandidate, length, mt usable_of_covered positive⟩

/-- Every weight has expectation 1. -/
theorem ex_weight (r : ℕ) (v : U) : 𝐄 Z ∼ selection f r, weight f Z v = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simpa only [ex_process_succ, weight_round] using ih

/-- The number of trials so far is at most `n P ln P / (2 κ L)`. -/
theorem trials_so_far (hr : r ≤ roundCount) : (r * k : ℝ) ≤ n * (P : ℝ) ^ 5 * log P / (2 * L) := by
  have := log_nonneg one_le_P
  exact (le_div_iff₀ k_pos).1 ((Nat.le_floor_iff (by positivity)).1 hr)

/-! ## Step 1: products of weights -/

/-- Two weights are correlated only in proportion to the codegree of their points. -/
theorem ex_weight_mul (admissible : Admissible f) (r : ℕ) (u v : U) :
    𝐄 Z ∼ selection f r, weight f Z u * weight f Z v ≤ 1 + r * k / (n * (P : ℝ) ^ 2) * codegree f u v := by
  induction r with
  | zero => simp [weight]
  | succ r ih =>
    refine (Law.ex_mono (selection f r) fun Z => weight_mul_round Z admissible u v).trans ?_
    rw [Law.ex_add, Law.ex_const, Nat.cast_succ]
    linear_combination ih

/-- **Equation (6.2).** The weight of a point is nearly uncorrelated with the weights on its truncated run. -/
theorem products_of_weights (hr : r ≤ roundCount) {u : U} (hu : u ∈ W f) :
    ∑ v ∈ Q f u, 𝐄 Z ∼ selection f r, weight f Z u * weight f Z v ≤ 2 * L := by
  have := log_nonneg one_le_P
  have small : 3 * log P ≤ 2 * (η * P) := by nlinarith only [log_P_sq_le, nine_le_log_P]
  calc _ ≤ ∑ v ∈ Q f u, (1 + r * k / (n * (P : ℝ) ^ 2) * codegree f u v) :=
      sum_le_sum fun v _ => ex_weight_mul (admissible_of_mem_W hu) r u v
    _ = #(Q f u) + r * k / (n * (P : ℝ) ^ 2) * ∑ v ∈ Q f u, (codegree f u v : ℝ) := by
      rw [sum_add_distrib, sum_const, nsmul_one, mul_sum]
    _ ≤ L + n * (P : ℝ) ^ 5 * log P / (2 * L) / (n * (P : ℝ) ^ 2) * (3 * κL * (L / η)) := by
      grw [few_triangles hu, trials_so_far hr, card_Q f u]
    _ = L + 3 * log P / (2 * (η * P)) * L := by rw [← pow_mul_κL]; push_cast; field_simp
    _ ≤ 2 * L := by grw [div_le_one_of_le₀ small (by positivity)]; linarith

/-! ## Step 2: few weights become large -/

/-- Each trial adds at most `κ L |W| / (n P)` to the expected sum of `p ln p`. -/
theorem ex_concentration (hr : r ≤ roundCount) :
    𝐄 Z ∼ selection f r, concentration f Z ≤ r * k / (2 * n * (P : ℝ) ^ 5) * (#(W f) * (2 * L)) := by
  induction r with
  | zero => simp [concentration, weight]
  | succ r ih =>
    have earlier := Nat.le_of_succ_le hr
    refine (Law.ex_mono (selection f r) concentration_round).trans ?_
    simp only [Law.ex_add, Law.ex_const_mul, Law.ex_sum]
    grw [ih earlier, sum_le_mul le_rfl (by positivity) fun u hu => products_of_weights earlier hu]
    exact le_of_eq (by push_cast; ring)

/-- Until the last round, at least half of the weight is expected to be usable. -/
theorem half_usable (hr : r ≤ roundCount) : (#(W f) : ℝ) / 2 ≤ 𝐄 Z ∼ selection f r, ∑ u ∈ W f, usable f Z u := by
  have : 0 < log P := by linarith [nine_le_log_P]
  have : (0 : ℝ) ≤ #(W f) * (2 * L) := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  calc (#(W f) : ℝ) / 2
      = #(W f) - n * (P : ℝ) ^ 5 * log P / (2 * L) / (2 * n * (P : ℝ) ^ 5) * (#(W f) * (2 * L)) / log P := by
        field_simp; ring
    _ ≤ #(W f) - (𝐄 Z ∼ selection f r, concentration f Z) / log P := by grw [ex_concentration hr, trials_so_far hr]
    _ = 𝐄 Z ∼ selection f r, ∑ u ∈ W f, (weight f Z u - weight f Z u * log (weight f Z u) / log P) := by
      simp only [sum_sub_distrib, ← sum_div, Law.ex_sub, Law.ex_div_const, concentration, Law.ex_sum, ex_weight,
        sum_const, nsmul_one]
    _ ≤ _ := Law.ex_mono _ fun Z => sum_le_sum fun u _ => (isWeight_weight f Z u).le_unfrozen

/-- **Lemma 6.3(c).** In every round, a trial selects a point with probability at least `η / (16 P ^ 5)`. -/
theorem selection_rate (admissible : Admissible f) (hr : r < roundCount) :
    η / (16 * (P : ℝ) ^ 5) ≤
      𝐄 Z ∼ selection f r, 𝐄 e : Location, Pr[τ ∼ drawTrial f (usable f Z) e | τ.entry ≠ 0] := by
  simp only [fun Z => ex_pr_selects (f := f) (usable_nonneg f Z) (usable_le_P f Z), Law.ex_div_const]
  grw [← half_usable hr.le, ← admissible.with_W.large]
  exact le_of_eq (by field_simp; ring)

end FunctionInversion
