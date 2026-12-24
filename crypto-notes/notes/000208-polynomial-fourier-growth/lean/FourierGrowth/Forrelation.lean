import FourierGrowth.Circuits
import FourierGrowth.Forrelation.BansalSinha
import FourierGrowth.Forrelation.Quantum
import Shared.LinearAlgebra.GrowthTactic
/-!
# Quantum algorithms (Section 6.3)

A solution of Forrelation has large Fourier growth (`bansal_sinha`), and a small circuit does not (Theorem 1.2). A
quantum algorithm solves the problem in polylogarithmic time, with a constant number of queries (`easy_for_quantum`).

The lower bound is proved for ℓ ≥ 2 strings and all thresholds 0 < no < yes ≤ (3/5)^(ℓ - 1), which we call
`Admissible`. Forrelation and its ℓ-fold variant are two cases.
-/
namespace FourierGrowth
open Complexity Real Filter Forrelation

namespace Forrelation.Admissible
variable {p h ℓ : ℕ} {yes no : ℝ} (thresholds : Admissible ℓ yes no)
include thresholds

/-- The two bounds on the Fourier growth of a circuit for the problem, put together. -/
theorem le_log_size (hp : p.Prime) (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ (f : (Position ℓ m → Bool) → Bool) (s : ℕ), max (ℓ * 2 ^ m) 4 ≤ s →
      SolvesForrelation yes no f → InSizeDepth (.andOrMod p) f s h →
        c * (ℓ * 2 ^ m : ℝ) ^ ((1 - 1 / ℓ) / (4 * h) : ℝ) ≤ log s := by
  have prime : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  have depth : (0 : ℝ) < h := Nat.cast_pos.2 hh
  have two := log_pos one_lt_two
  obtain ⟨a, pos, large⟩ := bansal_sinha thresholds
  obtain ⟨c, pos, root⟩ : ∃ c > (0 : ℝ), c ^ (2 * h) ≤ a / 2 :=
    ⟨_, by positivity, (rpow_inv_natCast_pow (half_pos pos).le (by omega)).le⟩
  refine ⟨log 2 / (25 * (p : ℝ) ^ 2) * c, by positivity, large.mono fun m large f s hs solves circuit => ?_⟩
  have log_s : 0 ≤ logb 2 s := logb_nonneg one_lt_two (Nat.one_le_cast.2 (by omega))
  have both : a * (ℓ * 2 ^ m : ℝ) ^ ((1 - 1 / ℓ) / 2 : ℝ) ≤ 2 * (25 * (p : ℝ) ^ 2 * logb 2 s) ^ (2 * h) :=
    large f _ (by positivity) solves fun fixed => circuit_growth_restrict hp hh (by simpa using hs) circuit fixed ℓ
  have roots : c * (ℓ * 2 ^ m : ℝ) ^ ((1 - 1 / ℓ) / (4 * h) : ℝ) ≤ 25 * (p : ℝ) ^ 2 * logb 2 s := by
    refine le_of_pow_le_pow_left₀ (n := 2 * h) (by omega) (by positivity) ?_
    rw [mul_pow c, ← rpow_mul_natCast (by positivity),
      show ((1 - 1 / ℓ) / (4 * h) * (2 * h : ℕ) : ℝ) = (1 - 1 / ℓ) / 2 by push_cast; field_simp; ring]
    exact (mul_le_mul_of_nonneg_right root (by positivity)).trans (by linarith)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left roots (by positivity)).trans_eq ?_
  rw [logb]
  field_simp

/-- **The problem is hard for circuits.** Theorem 1.2 wants a size of at least max(n, 4), which for large n is far below
the bound, so a smaller circuit can be padded. -/
theorem hard_for_circuits (hp : p.Prime) (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ (f : (Position ℓ m → Bool) → Bool) (s : ℕ),
      SolvesForrelation yes no f → InSizeDepth (.andOrMod p) f s h →
        exp (c * (ℓ * 2 ^ m : ℝ) ^ ((1 - 1 / ℓ) / (4 * h) : ℝ)) ≤ s := by
  obtain ⟨c, pos, bound⟩ := thresholds.le_log_size hp hh
  have strings := thresholds.strings
  have depth : (0 : ℝ) < h := Nat.cast_pos.2 hh
  have exponent : (0 : ℝ) < (1 - 1 / ℓ) / (4 * h) :=
    div_pos (sub_pos.2 ((div_lt_one (Nat.cast_pos.2 (by omega))).2 (Nat.one_lt_cast.2 strings))) (by positivity)
  generalize ((1 - 1 / ℓ) / (4 * h) : ℝ) = γ at *
  have padding : ∀ᶠ n : ℕ in atTop, n < exp (c * (n : ℝ) ^ γ) ∧ 4 < exp (c * (n : ℝ) ^ γ) := by growth
  obtain ⟨n₀, padding⟩ := eventually_atTop.1 padding
  refine ⟨c, pos, ?_⟩
  filter_upwards [bound, eventually_ge_atTop n₀] with m bound hm f s solves circuit
  obtain ⟨inputs, four⟩ := padding (ℓ * 2 ^ m)
    (hm.trans (m.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by omega))))
  have padded := bound f _ (le_max_right s _) solves (circuit.mono (le_max_left _ _) le_rfl)
  rw [le_log_iff_exp_le (Nat.cast_pos.2 (by omega))] at padded
  push_cast at padded inputs four
  exact (le_max_iff.1 padded).resolve_right (not_le.2 (max_lt inputs four))

/-- The promise is not empty on either side, and its two sides are disjoint, so the problem has a solution. -/
theorem nontrivial : ∀ᶠ m : ℕ in atTop,
    (∃ x : Position ℓ m → Bool, yes ≤ forrelation x) ∧ (∃ x : Position ℓ m → Bool, |forrelation x| ≤ no) ∧
      ∃ f : (Position ℓ m → Bool) → Bool, SolvesForrelation yes no f := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' thresholds.strings
  filter_upwards [eventually_ge_atTop 8, eventually_ex_forrelation_sq_le k (pow_pos thresholds.pos 2)] with m hm square
  refine ⟨?_, ?_, fun x => yes ≤ forrelation x, fun x => ⟨decide_eq_true, fun low => decide_eq_false ?_⟩⟩
  · obtain ⟨x, hx⟩ := (inputs (m := m) (k + 1) 1).exists_ex_le forrelation
    exact ⟨x, thresholds.lt_mean.le.trans ((pow_le_ex_forrelation hm).trans hx)⟩
  · obtain ⟨x, hx⟩ := (inputs (m := m) (k + 1) 0).exists_le_ex fun x => forrelation x ^ 2
    exact ⟨x, abs_le_of_sq_le_sq (hx.trans square) thresholds.pos.le⟩
  · exact not_le.2 (((le_abs_self _).trans low).trans_lt thresholds.gap)

end Forrelation.Admissible

/-! ## Forrelation -/

theorem forrelation_hard_for_circuits : ForrelationHardForCircuits := by
  intro p h hp hh
  have depth : (0 : ℝ) < h := Nat.cast_pos.2 hh
  have hard := admissible_two.hard_for_circuits hp hh
  rwa [show ((1 - 1 / (2 : ℕ)) / (4 * h) : ℝ) = 1 / (8 * h) by push_cast; field_simp; ring] at hard

theorem forrelation_easy_for_quantum : ForrelationEasyForQuantum :=
  easy_for_quantum two_pos admissible_two.pos.le admissible_two.gap

/-! ## The ℓ-fold variant -/

theorem forrelation_needs_growth : ForrelationNeedsGrowth := fun _ hℓ => bansal_sinha (admissible_multifold hℓ)

theorem multifold_hard_for_circuits : MultifoldHardForCircuits := fun _ _ _ hp hh hℓ =>
  (admissible_multifold hℓ).hard_for_circuits hp hh

theorem multifold_easy_for_quantum : MultifoldEasyForQuantum := fun _ hℓ =>
  easy_for_quantum (by omega) (admissible_multifold hℓ).pos.le (admissible_multifold hℓ).gap

end FourierGrowth
