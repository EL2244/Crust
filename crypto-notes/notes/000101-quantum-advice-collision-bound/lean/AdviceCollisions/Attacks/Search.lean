import Shared.Quantum.Algorithms.Grover
import Shared.Quantum.Algorithms.Classical
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Part
import Shared.LinearAlgebra.Estimates

/-!
# Grover's search for a target (Section 2)

In `u` rounds, Grover's search tries the equivalent of `u²` inputs of a random function with `N` values. So it reaches a target in a
given table with probability about `(size of the table) · u² / N`.
-/

noncomputable section
namespace AdviceCollisions.Attacks
open Finset Shared.Quantum

/-! ## The gain from amplification -/

/-- A lower bound on Grover's probability of success, if a fraction `p` is marked and the search multiplies the angle by `k`. The
second term allows for overshooting. -/
def amplified (k p : ℝ) : ℝ := (k ^ 2 * p - k ^ 4 * p ^ 2) / 4

open Real in
theorem amplified_le_sin_sq {k θ : ℝ} (hk : 0 ≤ k) (nonneg : 0 ≤ θ) (acute : θ ≤ π / 2) :
    amplified k (sin θ ^ 2) ≤ sin (k * θ) ^ 2 := by
  have jordan {x : ℝ} (nonneg : 0 ≤ x) (acute : x ≤ π / 2) : 2 * x ≤ sin x * π := by
    rw [← div_le_iff₀ pi_pos, ← div_mul_eq_mul_div]
    exact mul_le_sin nonneg acute
  have sin_nonneg {x : ℝ} (nonneg : 0 ≤ x) (acute : x ≤ π / 2) : 0 ≤ sin x :=
    sin_nonneg_of_nonneg_of_le_pi nonneg (by linarith [pi_pos])
  have amplitude := mul_nonneg hk (sin_nonneg nonneg acute)
  rw [amplified]
  rcases le_total (k * sin θ) 1 with small | large
  · have turned : k * θ ≤ π / 2 := by
      linarith [mul_le_mul_of_nonneg_left (jordan nonneg acute) hk, mul_le_mul_of_nonneg_right small pi_pos.le]
    have half : k * sin θ ≤ 2 * sin (k * θ) := by
      linarith [jordan (mul_nonneg hk nonneg) turned, mul_le_mul_of_nonneg_left (sin_le nonneg) hk,
        mul_le_mul_of_nonneg_left pi_le_four (sin_nonneg (mul_nonneg hk nonneg) turned)]
    linarith [pow_le_pow_left₀ amplitude half 2, pow_nonneg amplitude 4]
  · linarith [pow_le_pow_right₀ large (by decide : 2 ≤ 4), sq_nonneg (sin (k * θ))]

variable {X Y C : Type} [Fintype Y] [DecidableEq Y] [Fintype C] [Nonempty C] {u : ℕ}

/-- The fraction of the candidates that hit a target is random. Its first two moments show that the search rarely overshoots. -/
theorem le_ex_amplified [Nonempty Y] (targets : Finset Y) {k : ℝ} (few : k ^ 2 * (targets.card / Fintype.card Y) ≤ 1 / 4)
    (many : k ^ 2 / Fintype.card C ≤ 1 / 2) : k ^ 2 * (targets.card / Fintype.card Y) / 16 ≤
      (unif (C → Y)).ex fun g => amplified k ((unif C).pr fun c => g c ∈ targets) := by
  have pos : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  have mean := Law.ex_pi_sum (fun _ : C => unif Y) univ fun _ y => if y ∈ targets then 1 else 0
  have second := Law.variance_pi_sum (fun _ : C => unif Y) univ fun _ y => if y ∈ targets then 1 else 0
  rw [Law.variance_eq, mean, sub_eq_iff_eq_add] at second
  have nonneg := (unif Y).pr_nonneg (· ∈ targets)
  rw [← pr_unif_mem] at few ⊢
  simp only [amplified, (unif C).pr_eq, ex_unif C, div_pow, Law.ex_div_const, Law.ex_sub, Law.ex_const_mul]
  rw [unif_fun, mean, second]
  simp only [Law.variance_indicator, ← Law.pr_eq, sum_const, card_univ, nsmul_eq_mul]
  generalize (unif Y).pr (· ∈ targets) = q at nonneg few
  generalize (Fintype.card C : ℝ) = n at pos many
  calc _ = k ^ 2 * q / 4 * (1 - 1 / 4 - 1 / 2 + 0) := by ring
    _ ≤ k ^ 2 * q / 4 * (1 - k ^ 2 * q - k ^ 2 / n + k ^ 2 / n * q) := by gcongr; positivity
    _ = _ := by field_simp; ring

/-! ## The search -/

variable [DecidableEq C]

/-- The result of Grover's search, with `u - 1` iterations, for a candidate whose input `H` sends to a target. -/
def search (input : C → X) (u : ℕ) (targets : Finset Y) (H : X → Y) : Law C :=
  (grover_search C (u - 1)).choose.law (phaseOracle fun c => H (input c) ∈ targets) (isUnitary_phaseOracle _)

omit [Fintype Y] in
theorem amplified_le_pr_search (input : C → X) (hu : 1 ≤ u) (targets : Finset Y) (H : X → Y) :
    amplified (2 * u - 1) ((unif C).pr fun c => H (input c) ∈ targets) ≤
      (search input u targets H).pr fun c => H (input c) ∈ targets := by
  have grover := (grover_search C (u - 1)).choose_spec.2 fun c => H (input c) ∈ targets
  simp only [decide_eq_true_eq] at grover
  have nonneg := (unif C).pr_nonneg fun c => H (input c) ∈ targets
  have le_one := (unif C).pr_le_one fun c => H (input c) ∈ targets
  generalize ((unif C).pr fun c => H (input c) ∈ targets) = p at grover nonneg le_one
  have angle : p = Real.sin (Real.arcsin √p) ^ 2 := by
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) (Real.sqrt_le_one.2 le_one), Real.sq_sqrt nonneg]
  rw [search, QueryAlgorithm.pr_law, grover _ angle, show (2 * u - 1 : ℝ) = 2 * (u - 1 : ℕ) + 1 by rw [Nat.cast_pred hu]; ring]
  conv_lhs => rw [angle]
  exact amplified_le_sin_sq (by positivity) (Real.arcsin_nonneg.2 (Real.sqrt_nonneg p)) (Real.arcsin_le_pi_div_two _)

variable [Fintype X] [AddCommGroup Y]

/-- An iteration takes two queries, and one more query tells which value the candidate leads to. -/
theorem hasQueryAlgorithm_search [DecidableEq X] (input : C → X) (u : ℕ) (targets : Finset Y) {α : Type} (output : C → Y → α) :
    HasQueryAlgorithm standardOracle (fun H => (search input u targets H).map fun c => output c (H (input c)))
      (2 * (u - 1) + 1) := by
  have : Nonempty X := ⟨input (Classical.arbitrary C)⟩
  have marks := QueryImplements.phaseOracle_of_value (fun H : X → Y => H) input fun _ y => y ∈ targets
  exact ((((grover_search C (u - 1)).choose.hasQueryAlgorithm fun _ => isUnitary_phaseOracle _).mono
    (grover_search C (u - 1)).choose_spec.1).substitute marks).bind isUnitary_standardOracle fun c =>
      (HasQueryAlgorithm.read (fun H : X → Y => H) (input c)).map (output c)

/-- **The search reaches a target with probability about `(size of the table) · u² / N`.** The table may depend on the function,
except at the candidates. -/
theorem le_ex_pr_search {input : C → X} (injective : input.Injective) (hu : 1 ≤ u) (many : 8 * u ^ 2 ≤ Fintype.card C)
    (targets : (X → Y) → Finset Y) (independent : ∀ H g, targets (Function.extend input g H) = targets H)
    (few : ∀ H, 16 * ((targets H).card * u ^ 2) ≤ Fintype.card Y) :
    ((unif (X → Y)).ex fun H => (targets H).card) * (u ^ 2 / (16 * Fintype.card Y)) ≤
      (unif (X → Y)).ex fun H => (search input u (targets H) H).pr fun c => H (input c) ∈ targets H := by
  have one_le : (1 : ℝ) ≤ u := Nat.one_le_cast.2 hu
  have lower : (u : ℝ) ^ 2 ≤ (2 * u - 1) ^ 2 := pow_le_pow_left₀ u.cast_nonneg (by linarith) 2
  have upper : (2 * u - 1 : ℝ) ^ 2 ≤ 4 * u ^ 2 := by linarith
  -- Draw the values at the candidates afresh.
  conv_rhs => rw [← ex_unif_comp (law_extend injective), ex_unif_pair]
  rw [← Law.ex_mul_const]
  refine Law.ex_mono _ fun H => le_trans ?_ (Law.ex_mono _ fun g => amplified_le_pr_search input hu _ _)
  simp only [independent, injective.extend_apply]
  have nonneg : (0 : ℝ) ≤ (targets H).card := Nat.cast_nonneg _
  refine le_trans ?_ (le_ex_amplified (targets H) ?_ ?_)
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right lower (div_nonneg nonneg (Nat.cast_nonneg _))) (by norm_num))
    ring
  · have : 16 * ((targets H).card * u ^ 2 : ℝ) ≤ Fintype.card Y := by exact_mod_cast few H
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    linarith [mul_le_mul_of_nonneg_right upper nonneg]
  · have : (8 * u ^ 2 : ℝ) ≤ Fintype.card C := by exact_mod_cast many
    rw [div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    linarith

end AdviceCollisions.Attacks
