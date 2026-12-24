import FunctionInversion.Selection.Trials
import FunctionInversion.Selection.Weights

/-!
# The random process

The process keeps a weight for each point, which starts at 1. A round selects points in proportion to the weights at its
start, and each of its trials updates the weights. This file defines the process and finds what one round does in
expectation.
-/

noncomputable section
namespace FunctionInversion
open Finset Real

variable [Parameters] [Setting] (f : U → Y)

/-- The number of rounds. The paper's `A` is `roundCount * k`. -/
def roundCount : ℕ := ⌊n * (P : ℝ) ^ 5 * Real.log P / (2 * L) / k⌋₊

/-- The weight of the point `v` after the given rounds. -/
def weight : List Round → U → ℝ
  | [], _ => 1
  | ⟨e, τs⟩ :: Z, v =>
    reweighAll (drawTrial f (fun u => unfrozen (weight Z u)) e) (fun τ => v ∈ τ.covered e f) τs (weight Z v)

/-- The numbers `q` of the round that follows the rounds `Z`. -/
def usable (f : U → Y) (Z : List Round) : U → ℝ := fun u => unfrozen (weight f Z u)

/-- A round picks a uniform location, and makes `k` independent trials there. -/
def drawRound (Z : List Round) : Law Round :=
  (unif Location).bind fun e => (samples (drawTrial f (usable f Z) e) k).map (Round.mk e)

/-- The first `r` rounds of the selection process. -/
abbrev selection (r : ℕ) : Law (List Round) := process (drawRound f) r

/-! ## The values of the weights -/

theorem isWeight_weight : ∀ (Z : List Round) (v : U), IsWeight (weight f Z v)
  | [], _ => .inr ⟨le_rfl, show (1 : ℝ) ≤ 2 * P by linarith [one_le_P]⟩
  | ⟨e, τs⟩ :: Z, v => (isWeight_weight Z v).reweighAll
    (pr_covers_le_half (fun u => (isWeight_weight Z u).unfrozen_nonneg) (fun _ => unfrozen_le_P _) e v) τs

theorem usable_nonneg (Z : List Round) (u : U) : 0 ≤ usable f Z u := (isWeight_weight f Z u).unfrozen_nonneg
theorem usable_le_P (Z : List Round) (u : U) : usable f Z u ≤ P := unfrozen_le_P _

variable {f}

/-- A point that has been covered is never selected again. -/
theorem usable_of_covered {Z : List Round} {u : U} (h : Covered Z f u) : usable f Z u = 0 := by
  obtain ⟨R, mem, covers⟩ := h
  induction mem with
  | head Z => exact unfrozen_reweighAll (.inr covers)
  | tail R' _ ih => exact unfrozen_reweighAll (.inl ih)

/-! ## One round -/

variable (Z : List Round)

private theorem rarely_covered (e : Location) (v : U) :
    Pr[τ ∼ drawTrial f (usable f Z) e | v ∈ τ.covered e f] ≤ 1 / 2 :=
  pr_covers_le_half (usable_nonneg f Z) (usable_le_P f Z) e v

/-- Each weight is a martingale. -/
theorem weight_round (v : U) : 𝐄 R ∼ drawRound f Z, weight f (R :: Z) v = weight f Z v :=
  (Law.ex_congr _ fun e => ex_reweighAll (rarely_covered Z e v) _ k).trans (Law.ex_const (unif Location) _)

/-- A trial covers two given points only if it selects a point whose run goes through both. -/
theorem pr_covers_both (admissible : Admissible f) (u v : U) :
    𝐄 e : Location, Pr[τ ∼ drawTrial f (usable f Z) e | u ∈ τ.covered e f ∧ v ∈ τ.covered e f] ≤
      codegree f u v * P / (4 * n * (P : ℝ) ^ 5) := by
  rw [ex_pr_covered (usable_nonneg f Z) (usable_le_P f Z) (fun A => u ∈ A ∧ v ∈ A) (by simp)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (usable_le_P f Z w) (ind_nonneg _)).trans ?_
  rw [← sum_mul, sum_ind]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_truncated_le_codegree admissible u v)) P_pos.le

/-- The product of two weights grows in proportion to the codegree. -/
theorem weight_mul_round (admissible : Admissible f) (u v : U) :
    𝐄 R ∼ drawRound f Z, weight f (R :: Z) u * weight f (R :: Z) v ≤
      weight f Z u * weight f Z v + k / (n * (P : ℝ) ^ 2) * codegree f u v :=
  calc _ ≤ 𝐄 e : Location, (weight f Z u * weight f Z v +
        k * (4 * (P : ℝ) ^ 2 * Pr[τ ∼ drawTrial f (usable f Z) e | u ∈ τ.covered e f ∧ v ∈ τ.covered e f])) :=
      Law.ex_mono (unif Location) fun e => ex_reweighAll_mul (rarely_covered Z e u) (rarely_covered Z e v)
        (isWeight_weight f Z u) (isWeight_weight f Z v) k
    _ ≤ weight f Z u * weight f Z v + k * (4 * (P : ℝ) ^ 2 * (codegree f u v * P / (4 * n * (P : ℝ) ^ 5))) := by
      simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul]
      gcongr
      exact pr_covers_both Z admissible u v
    _ = _ := by field_simp

variable (f) in
/-- The sum of `p ln p` over the weights of `W`. It measures how far the weight has collected on a few points. -/
def concentration : ℝ := ∑ v ∈ W f, weight f Z v * log (weight f Z v)

/-- The weight that a trial covers is governed by the products of weights along the truncated runs. -/
theorem weight_covered_le :
    ∑ v ∈ W f, (𝐄 e : Location, Pr[τ ∼ drawTrial f (usable f Z) e | v ∈ τ.covered e f]) * weight f Z v ≤
      (∑ u ∈ W f, ∑ v ∈ Q f u, weight f Z u * weight f Z v) / (4 * n * (P : ℝ) ^ 5) := by
  have nonneg (v : U) := (isWeight_weight f Z v).nonneg
  simp only [fun v => ex_pr_covered (f := f) (usable_nonneg f Z) (usable_le_P f Z) (v ∈ ·) (notMem_empty v),
    div_mul_eq_mul_div, ← sum_div, sum_mul, mul_assoc (ind _)]
  rw [sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (by positivity)
  refine (sum_le_univ_sum_of_nonneg fun v =>
    mul_nonneg (ind_nonneg _) (mul_nonneg (usable_nonneg f Z u) (nonneg v))).trans ?_
  rw [sum_ind_mul]
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (isWeight_weight f Z u).unfrozen_le (nonneg v)

/-- The concentration grows by at most twice the weight that the trials are expected to cover. -/
theorem concentration_round : 𝐄 R ∼ drawRound f Z, concentration f (R :: Z) ≤
    concentration f Z + k / (2 * n * (P : ℝ) ^ 5) * ∑ u ∈ W f, ∑ v ∈ Q f u, weight f Z u * weight f Z v :=
  calc 𝐄 R ∼ drawRound f Z, concentration f (R :: Z)
      = ∑ v ∈ W f, 𝐄 R ∼ drawRound f Z, weight f (R :: Z) v * log (weight f (R :: Z) v) := Law.ex_sum _ _ _
    _ ≤ ∑ v ∈ W f, 𝐄 e : Location, (weight f Z v * log (weight f Z v) +
        k * (2 * Pr[τ ∼ drawTrial f (usable f Z) e | v ∈ τ.covered e f] * weight f Z v)) :=
      sum_le_sum fun v _ => Law.ex_mono (unif Location) fun e =>
        ex_reweighAll_mul_log (rarely_covered Z e v) (isWeight_weight f Z v) k
    _ = concentration f Z + k * (2 *
        ∑ v ∈ W f, (𝐄 e : Location, Pr[τ ∼ drawTrial f (usable f Z) e | v ∈ τ.covered e f]) * weight f Z v) := by
      simp only [Law.ex_add, Law.ex_const, mul_assoc, Law.ex_const_mul, Law.ex_mul_const, sum_add_distrib, ← mul_sum,
        concentration]
    _ ≤ _ := by grw [weight_covered_le Z]
    _ = _ := by ring

end FunctionInversion
