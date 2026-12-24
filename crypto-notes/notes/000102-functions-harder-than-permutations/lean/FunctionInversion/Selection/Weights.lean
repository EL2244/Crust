import FunctionInversion.Background.Probability
import FunctionInversion.Parameters

/-!
# How a round changes a weight

A trial sets the weight of a point to 0 if it covers the point. If it does not, it raises the weight by just enough to
keep the expectation. A weight that has risen above `P` is frozen.

This file follows one or two weights through the independent trials of a round. A trial is an outcome `τ` of any law
`μ`. All that matters of a point is the event `c τ` that the trial covers it, which has probability at most `1 / 2`.
-/

noncomputable section
namespace FunctionInversion
open Real

variable [Parameters] {Ω : Type}

/-- The weight `p` after the trial `τ`. -/
def reweigh (μ : Law Ω) (c : Ω → Prop) (τ : Ω) (p : ℝ) : ℝ :=
  if p ≤ P then 𝟙[¬c τ] * (p / (1 - μ.pr c)) else p

/-- The weight `p` after a list of trials. -/
def reweighAll (μ : Law Ω) (c : Ω → Prop) (τs : List Ω) (p : ℝ) : ℝ := τs.foldr (reweigh μ c) p

/-- The part of a weight that can be used for selection. A frozen weight cannot. -/
def unfrozen (p : ℝ) : ℝ := if p ≤ P then p else 0

/-- The values that a weight can take. -/
def IsWeight (p : ℝ) : Prop := p = 0 ∨ 1 ≤ p ∧ p ≤ 2 * P

variable {μ : Law Ω} {c c' : Ω → Prop} {p p' : ℝ}

/-! ## The values of a weight -/

theorem IsWeight.nonneg (hp : IsWeight p) : 0 ≤ p := hp.elim Eq.ge fun h => zero_le_one.trans h.1

theorem IsWeight.reweigh (hp : IsWeight p) (rare : μ.pr c ≤ 1 / 2) (τ : Ω) : IsWeight (reweigh μ c τ p) := by
  unfold FunctionInversion.reweigh
  split_ifs with small
  swap
  · exact hp
  by_cases covered : c τ
  · exact .inl (by simp [covered])
  obtain rfl | ⟨one, -⟩ := hp
  · exact .inl (by simp)
  have pos : 0 < 1 - μ.pr c := by linarith
  rw [ind_pos covered, one_mul]
  refine .inr ⟨(one_le_div pos).2 (by linarith [μ.pr_nonneg c]), (div_le_iff₀ pos).2 ?_⟩
  linarith [mul_le_mul_of_nonneg_left rare P_pos.le]

theorem IsWeight.reweighAll (hp : IsWeight p) (rare : μ.pr c ≤ 1 / 2) : ∀ τs, IsWeight (reweighAll μ c τs p)
  | [] => hp
  | τ :: τs => (hp.reweighAll rare τs).reweigh rare τ

theorem unfrozen_le_P (p : ℝ) : unfrozen p ≤ P := by
  unfold unfrozen
  split_ifs with small
  exacts [small, P_pos.le]

theorem IsWeight.unfrozen_nonneg (hp : IsWeight p) : 0 ≤ unfrozen p := by
  unfold unfrozen
  split_ifs
  exacts [hp.nonneg, le_rfl]

theorem IsWeight.unfrozen_le (hp : IsWeight p) : unfrozen p ≤ p := by
  unfold unfrozen
  split_ifs
  exacts [le_rfl, hp.nonneg]

/-- The quantity `p ln p` bounds how much weight is frozen. -/
theorem IsWeight.le_unfrozen (hp : IsWeight p) : p - p * log p / log P ≤ unfrozen p := by
  have pos : 0 < log P := by linarith [nine_le_log_P]
  unfold unfrozen
  split_ifs with small
  · obtain rfl | ⟨one, -⟩ := hp
    · simp
    · exact sub_le_self _ (div_nonneg (mul_nonneg (by linarith) (log_nonneg one)) pos.le)
  · rw [sub_nonpos, le_div_iff₀ pos]
    exact mul_le_mul_of_nonneg_left (log_le_log P_pos (not_le.1 small).le) hp.nonneg

/-- A weight that is 0 or frozen never changes, and a point that is covered gets such a weight. -/
theorem unfrozen_reweighAll {τs : List Ω} (h : unfrozen p = 0 ∨ ∃ τ ∈ τs, c τ) :
    unfrozen (reweighAll μ c τs p) = 0 := by
  have trial (τ : Ω) (p : ℝ) (h : unfrozen p = 0 ∨ c τ) : unfrozen (reweigh μ c τ p) = 0 := by
    by_cases small : p ≤ P <;> rcases h with h | h <;> simp_all [unfrozen, reweigh, -not_le]
  induction τs with
  | nil => simpa [reweighAll] using h
  | cons τ τs ih => exact trial τ (reweighAll μ c τs p) (by grind)

/-! ## One trial -/

theorem ex_reweigh (rare : μ.pr c ≤ 1 / 2) (p : ℝ) : 𝐄 τ ∼ μ, reweigh μ c τ p = p := by
  unfold reweigh
  split_ifs
  · rw [Law.ex_mul_const, ex_ind, Law.pr_not, mul_div_cancel₀ _ (by linarith)]
  · exact μ.ex_const p

/-- Two weights become correlated only as far as a trial covers both points. -/
theorem ex_reweigh_mul (rare : μ.pr c ≤ 1 / 2) (rare' : μ.pr c' ≤ 1 / 2) (hp : 0 ≤ p) (hp' : 0 ≤ p') :
    𝐄 τ ∼ μ, reweigh μ c τ p * reweigh μ c' τ p' ≤ p * p' + 4 * (P : ℝ) ^ 2 * Pr[τ ∼ μ | c τ ∧ c' τ] := by
  have both := μ.pr_nonneg fun τ => c τ ∧ c' τ
  by_cases small : p ≤ P ∧ p' ≤ P
  swap
  · -- If one weight is frozen, the expectation of the product does not change.
    refine le_add_of_le_of_nonneg (le_of_eq ?_) (mul_nonneg (by positivity) both)
    obtain frozen | frozen := not_and_or.1 small
    · simp only [show ∀ τ, reweigh μ c τ p = p from fun _ => ite_eq_right frozen, Law.ex_const_mul, ex_reweigh rare']
    · simp only [show ∀ τ, reweigh μ c' τ p' = p' from fun _ => ite_eq_right frozen, Law.ex_mul_const, ex_reweigh rare]
  have half : 1 / 2 ≤ 1 - μ.pr c := by linarith
  have half' : 1 / 2 ≤ 1 - μ.pr c' := by linarith
  have neither : 𝐄 τ ∼ μ, 𝟙[¬c τ] * 𝟙[¬c' τ] ≤ (1 - μ.pr c) * (1 - μ.pr c') + Pr[τ ∼ μ | c τ ∧ c' τ] := by
    simp only [← ind_and, ← not_or, ex_ind, Law.pr_not]
    linarith [μ.pr_or_add_pr_and c c', mul_nonneg (μ.pr_nonneg c) (μ.pr_nonneg c')]
  simp only [reweigh, ite_eq_left small.1, ite_eq_left small.2, mul_mul_mul_comm _ (p / _), Law.ex_mul_const]
  generalize 1 - μ.pr c = a at *
  generalize 1 - μ.pr c' = a' at *
  generalize Pr[τ ∼ μ | c τ ∧ c' τ] = h at *
  have pos : 0 < a := by linarith
  have pos' : 0 < a' := by linarith
  calc _ ≤ (a * a' + h) * (p / a * (p' / a')) := by gcongr
    _ = p * p' + p / a * (p' / a') * h := by field_simp
    _ ≤ p * p' + P / (1 / 2) * (P / (1 / 2)) * h := by gcongr; exacts [small.1, small.2]
    _ = _ := by ring

/-- Since `-ln (1 - h) ≤ 2 h`, a trial raises `p ln p` by at most twice the weight that it is expected to cover. -/
theorem ex_reweigh_mul_log (rare : μ.pr c ≤ 1 / 2) (hp : 0 ≤ p) :
    𝐄 τ ∼ μ, reweigh μ c τ p * log (reweigh μ c τ p) ≤ p * log p + 2 * μ.pr c * p := by
  unfold reweigh
  split_ifs
  swap
  · rw [Law.ex_const]
    linarith [mul_nonneg (μ.pr_nonneg c) hp]
  obtain rfl | hp := hp.eq_or_lt
  · simp
  have pos : 0 < 1 - μ.pr c := by linarith
  have uncovered (τ : Ω) (a : ℝ) : 𝟙[¬c τ] * a * log (𝟙[¬c τ] * a) = 𝟙[¬c τ] * (a * log a) := by
    by_cases h : c τ <;> simp [h]
  have log_bound : -log (1 - μ.pr c) ≤ 2 * μ.pr c := by
    have : (1 - μ.pr c)⁻¹ ≤ 1 + 2 * μ.pr c := by
      rw [← one_div, div_le_iff₀ pos]
      linarith [mul_le_mul_of_nonneg_left rare (μ.pr_nonneg c)]
    linarith [one_sub_inv_le_log_of_pos pos]
  simp only [uncovered]
  rw [Law.ex_mul_const, ex_ind, Law.pr_not, ← mul_assoc, mul_div_cancel₀ _ pos.ne', log_div hp.ne' pos.ne']
  linarith [mul_le_mul_of_nonneg_left log_bound hp.le]

/-! ## Independent trials -/

/-- A weight is a martingale. -/
theorem ex_reweighAll (rare : μ.pr c ≤ 1 / 2) (p : ℝ) (j : ℕ) : 𝐄 τs ∼ samples μ j, reweighAll μ c τs p = p := by
  induction j with
  | zero => rfl
  | succ j ih => simpa only [ex_process_succ, reweighAll, List.foldr_cons, ex_reweigh rare] using ih

theorem ex_reweighAll_mul (rare : μ.pr c ≤ 1 / 2) (rare' : μ.pr c' ≤ 1 / 2) (hp : IsWeight p) (hp' : IsWeight p')
    (j : ℕ) : 𝐄 τs ∼ samples μ j, reweighAll μ c τs p * reweighAll μ c' τs p' ≤
      p * p' + j * (4 * (P : ℝ) ^ 2 * Pr[τ ∼ μ | c τ ∧ c' τ]) := by
  induction j with
  | zero => simp [reweighAll]
  | succ j ih =>
    rw [ex_process_succ]
    refine (Law.ex_mono _ fun τs =>
      ex_reweigh_mul rare rare' (hp.reweighAll rare τs).nonneg (hp'.reweighAll rare' τs).nonneg).trans ?_
    rw [Law.ex_add, Law.ex_const, Nat.cast_succ]
    linarith

theorem ex_reweighAll_mul_log (rare : μ.pr c ≤ 1 / 2) (hp : IsWeight p) (j : ℕ) :
    𝐄 τs ∼ samples μ j, reweighAll μ c τs p * log (reweighAll μ c τs p) ≤ p * log p + j * (2 * μ.pr c * p) := by
  induction j with
  | zero => simp [reweighAll]
  | succ j ih =>
    rw [ex_process_succ]
    refine (Law.ex_mono _ fun τs => ex_reweigh_mul_log rare (hp.reweighAll rare τs).nonneg).trans ?_
    rw [Law.ex_add, Law.ex_const_mul, ex_reweighAll rare, Nat.cast_succ]
    linarith

end FunctionInversion
