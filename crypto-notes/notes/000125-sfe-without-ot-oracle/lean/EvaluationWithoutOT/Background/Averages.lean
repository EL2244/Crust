import Shared.Probability.Basic
import Shared.Probability.Concentration.Martingale

/-! # Random bits, averages of bounded functions, and sums of probabilities -/

noncomputable section
namespace EvaluationWithoutOT
open Function

variable {Ω X Z : Type}

/-! ## Bits -/

theorem pr_bit_true (ν : Law Ω) (u : Ω → Bool) : ν.pr (u · = true) = ν.ex fun ω => (u ω).toNat :=
  (ν.pr_eq _).trans (ν.ex_congr fun ω => by cases u ω <;> simp)

theorem pr_bit_false (ν : Law Ω) (u : Ω → Bool) : ν.pr (u · = false) = 1 - ν.pr (u · = true) := by
  simp [← Law.pr_not]

/-- Exactly one of the two guesses at a bit is right. -/
theorem pr_guess_add (ν : Law Ω) (u : Ω → Bool) : ν.pr (false = u ·) + ν.pr (true = u ·) = 1 := by
  simp [pr_bit_false]

/-! ## Functions with values in [0, 1] -/

theorem toNat_mem_Icc (b : Bool) : (b.toNat : ℝ) ∈ Set.Icc 0 1 := by cases b <;> simp

theorem ex_mem_Icc (ν : Law Ω) {f : Ω → ℝ} {a b : ℝ} (h : ∀ ω, f ω ∈ Set.Icc a b) : ν.ex f ∈ Set.Icc a b :=
  ⟨ν.const_le_ex fun ω => (h ω).1, ν.ex_le_const fun ω => (h ω).2⟩

theorem sq_sub_le_one {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) : (a - b) ^ 2 ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).2 (Real.dist_le_of_mem_Icc_01 ha hb)

/-- The error of the best estimate from `σ` is uncorrelated with every function of `σ`. -/
theorem ex_mul_sub_condEx (ν : Law Ω) {σ : Ω → Z} (g : Ω → ℝ) (known : FactorsThrough g σ) (U : Ω → ℝ) :
    (ν.ex fun ω => g ω * (U ω - ν.condEx U σ ω)) = 0 := by
  simp only [mul_sub]
  rw [Law.ex_sub, ν.ex_mul_condEx known, sub_self]

/-! ## Sums of probabilities -/

/-- The events `F x` are disjoint, since `which` tells them apart, and they lie within `E`. -/
theorem sum_pr_le_of_disjoint (μ : Law Ω) {T : Finset X} {F : X → Ω → Prop} {E : Ω → Prop} (which : Ω → X)
    (h : ∀ x ∈ T, ∀ ω, F x ω → which ω = x ∧ E ω) : ∑ x ∈ T, μ.pr (F x) ≤ μ.pr E := calc
  _ ≤ ∑ x ∈ T, μ.pr E * ((μ.cond E).map which).mass x := Finset.sum_le_sum fun x hx =>
    (μ.pr_mono fun ω hω => (h x hx ω hω).symm).trans (μ.pr_mul_pr_cond E (which · = x)).ge
  _ ≤ _ := by
    rw [← Finset.mul_sum, ← Law.pr_mem]
    exact mul_le_of_le_one_right (Law.pr_nonneg ..) (Law.pr_le_one ..)

theorem sum_abs_mass_sub_le {μ ν : Law X} {ε : ℝ} (h : Close ε μ ν) (T : Finset X) :
    ∑ a ∈ T, |μ.mass a - ν.mass a| ≤ 2 * ε := by
  classical
  have total := h.statDist_le
  rw [statDist_eq_half_sum_of_subset (s := T ∪ (μ.support ∪ ν.support)) (fun _ h => by simp [h])
    fun _ h => by simp [h]] at total
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂ := μ.support ∪ ν.support))
    fun _ _ _ => abs_nonneg _).trans (by linarith)

end EvaluationWithoutOT
