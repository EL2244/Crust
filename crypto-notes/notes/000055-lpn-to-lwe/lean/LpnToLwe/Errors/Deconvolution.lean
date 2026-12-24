import LpnToLwe.Errors.Tails
import Shared.LinearAlgebra.Sums

/-!
# Undoing a rare error

Let `K` be a random move that nearly always stays put. We want a starting point whose law *after* the move is a given
law `D`. Since `K = 1 - ψ` for a small `ψ`, the geometric series `D + ψ D + ψ² D + ⋯` solves the equation. Where the
terms are small beside `D` the sum is positive, and so it is nearly a probability distribution.

This serves both for Gaussian errors (Proposition 11.1) and for rounding (Lemma 11.4).
-/

noncomputable section
namespace LpnToLwe
open Finset

variable {A : Type} [Fintype A]

/-- The operator `ψ = 1 - K` on signed measures. -/
def defect (K : A → Law A) (f : A → ℝ) (x : A) : ℝ := f x - ∑ z, f z * (K z).mass x

theorem sum_defect (K : A → Law A) (f : A → ℝ) : ∑ x, defect K f x = 0 := by
  simp only [defect, sum_sub_distrib]
  rw [sum_comm]
  simp [← mul_sum]

/-- If the move is driven by a rare error, `ψ` gains a factor `β`. -/
theorem RareError.abs_defect_le [DecidableEq A] {Q R : ℕ} {β B : ℝ} {χ : Law (ZMod Q)} (h : RareError R β χ)
    {move : A → ZMod Q → A} (stays : ∀ z, move z 0 = z) {f : A → ℝ} {x : A}
    (bound : ∀ e, e.val ≤ R → |f x - ∑ z, if move z e = x then f z else 0| ≤ B) :
    |defect (fun z => χ.map (move z)) f x| ≤ β * B := by
  have mean : defect (fun z => χ.map (move z)) f x = χ.ex fun e => f x - ∑ z, if move z e = x then f z else 0 := by
    rw [Law.ex_sub, Law.ex_const, Law.ex_sum]
    refine congrArg (f x - ·) (sum_congr rfl fun z _ => ?_)
    rw [Law.mass_map, Law.pr_eq, ← Law.ex_const_mul]
    exact χ.ex_congr fun _ => mul_boole _ _
  calc _ ≤ χ.ex fun e => if e ≠ 0 then B else 0 := by
        refine mean ▸ (χ.abs_ex_le _).trans (χ.ex_mono_support fun e he => ?_)
        by_cases zero : e = 0
        · simp [zero, stays]
        · exact (bound e (h.small e he)).trans (ite_eq_left zero).ge
    _ ≤ β * B := by
      rw [χ.ex_ite (· ≠ 0), mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right h.rare ((abs_nonneg _).trans (bound 0 (by simp)))

theorem close_of_mass_le_add {μ ν : Law A} {g : A → ℝ} (hg : ∀ x, 0 ≤ g x) (h : ∀ x, μ.mass x ≤ ν.mass x + g x) :
    Close (∑ x, g x) μ ν := close_of_pr_le fun E => by
  classical
  rw [μ.pr_eq_sum, ν.pr_eq_sum]
  refine (sum_le_sum fun x _ => h x).trans ?_
  rw [sum_add_distrib]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hg x)

/-- **The geometric series.** Suppose that its terms fall at the rate `θ` relative to `D + r`, where the remainder `r`
has total mass `τ`. Then `t` terms, together with `r`, give a law that the move takes close to `D`. -/
theorem exists_bind_close (K : A → Law A) (D : Law A) {r : A → ℝ} {θ τ : ℝ} {t : ℕ} (r0 : ∀ x, 0 ≤ r x)
    (total : ∑ x, r x = τ) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1 / 2)
    (bound : ∀ i ≤ t, ∀ x, |(defect K)^[i + 1] D.mass x| ≤ θ ^ i * ((D.mass x + r x) / 2)) :
    ∃ μ : Law A, Close (θ ^ t + 2 * τ) D (μ.bind K) := by
  have τ0 : 0 ≤ τ := total ▸ sum_nonneg fun x _ => r0 x
  have positive (x) : 0 ≤ D.mass x + r x := add_nonneg (D.mass_nonneg x) (r0 x)
  let w (x) := r x + ∑ i ∈ range (t + 1), (defect K)^[i] D.mass x
  have w0 (x) : 0 ≤ w x := by
    have terms := sum_le_sum fun i (hi : i ∈ range t) => (abs_le.1 (bound i (mem_range.1 hi).le x)).1
    have series := Real.sum_pow_le_two_mul_pow (s := range t) (m := 0) θ0 θ1 fun i _ => i.zero_le
    rw [sum_neg_distrib, ← sum_mul] at terms
    simp only [w, sum_range_succ', Function.iterate_zero, id]
    nlinarith [positive x]
  have w1 : ∑ x, w x = τ + 1 := by
    rw [sum_add_distrib, total, sum_comm, sum_range_succ']
    simp only [Function.iterate_succ_apply', sum_defect]
    simp
  -- After the move, the series telescopes.
  have moved (x) : D.mass x - (defect K)^[t + 1] D.mass x ≤ ∑ z, w z * (K z).mass x := by
    simp only [w, add_mul, sum_add_distrib, sum_mul]
    refine le_add_of_nonneg_of_le (sum_nonneg fun z _ => mul_nonneg (r0 z) (Law.mass_nonneg _ _)) (le_of_eq ?_)
    rw [sum_comm]
    refine (sum_range_sub' (fun i => (defect K)^[i] D.mass x) (t + 1)).symm.trans (sum_congr rfl fun i _ => ?_)
    rw [Function.iterate_succ_apply', defect, sub_sub_cancel]
  let μ := Law.ofMass (w · / (τ + 1)) (fun x => div_nonneg (w0 x) (by positivity))
    (by rw [← sum_div, w1, div_self (by positivity)])
  refine ⟨μ, (close_of_mass_le_add (g := fun x => τ * (μ.bind K).mass x + θ ^ t * (D.mass x + r x))
    (fun x => add_nonneg (mul_nonneg τ0 (Law.mass_nonneg _ _)) (mul_nonneg (pow_nonneg θ0 t) (positive x)))
    fun x => ?_).mono ?_⟩
  · have : (τ + 1) * (μ.bind K).mass x = ∑ z, w z * (K z).mass x := by
      rw [Law.mass_bind, Law.ex_ofMass, mul_sum]
      exact sum_congr rfl fun z _ => by field_simp
    linarith [moved x, (abs_le.1 (bound t le_rfl x)).2, mul_nonneg (pow_nonneg θ0 t) (positive x)]
  · simp only [sum_add_distrib, ← mul_sum, Law.sum_mass, total]
    nlinarith [pow_le_one₀ (n := t) θ0 (by linarith)]

end LpnToLwe
