import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.Chebyshev
/-! Pinsker's inequality on a finite space, with the sharp constant 1/2. -/
namespace HashProofs
open Finset

theorem log_lower {x : ℝ} (hx : 0 < x) :
    (5 * x ^ 2 - 4 * x - 1) / (2 * x ^ 2 + 4 * x) ≤ Real.log x := by
  set g : ℝ → ℝ := fun y => Real.log y - (5 * y ^ 2 - 4 * y - 1) / (2 * y ^ 2 + 4 * y) with hg
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt g ((y - 1) ^ 3 / (y ^ 2 * (y + 2) ^ 2)) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => 5 * y ^ 2 - 4 * y - 1) (10 * y - 4) y := by
      have := (((hasDerivAt_pow 2 y).const_mul 5).sub ((hasDerivAt_id y).const_mul 4)).sub_const 1
      convert this using 1
      · ext; simp
      · simp; ring
    have h2 : HasDerivAt (fun y : ℝ => 2 * y ^ 2 + 4 * y) (4 * y + 4) y := by
      have := (((hasDerivAt_pow 2 y).const_mul 2).add ((hasDerivAt_id y).const_mul 4))
      convert this using 1
      · ext; simp
      · simp; ring
    have hne : 2 * y ^ 2 + 4 * y ≠ 0 := by positivity
    have := (Real.hasDerivAt_log hy.ne').sub (h1.div h2 hne)
    convert this using 1
    have h3 : y + 2 ≠ 0 := by positivity
    have h4 : 2 * y ^ 2 + 4 * y = 2 * y * (y + 2) := by ring
    rw [h4]
    field_simp
    ring
  have g1 : g 1 = 0 := by simp [hg]; norm_num
  suffices 0 ≤ g x by simpa [hg] using this
  rcases lt_trichotomy x 1 with h | h | h
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope g _ h
      (fun y hy => (hd y (lt_of_lt_of_le hx hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => hd y (lt_trans hx hy.1))
    have hc0 : 0 < c := lt_trans hx hc.1
    have : (c - 1) ^ 3 / (c ^ 2 * (c + 2) ^ 2) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have : c - 1 ≤ 0 := by linarith [hc.2]
      nlinarith [sq_nonneg (c - 1)]
    rw [hs, g1, div_nonpos_iff] at this
    rcases this with h' | h' <;> linarith [h'.1, h'.2]
  · rw [h, g1]
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope g _ h
      (fun y hy => (hd y (lt_of_lt_of_le one_pos hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => hd y (lt_trans one_pos hy.1))
    have hc0 : 0 < c - 1 := by linarith [hc.1]
    have : 0 ≤ (c - 1) ^ 3 / (c ^ 2 * (c + 2) ^ 2) := by positivity
    rw [hs, g1, div_nonneg_iff] at this
    rcases this with h' | h' <;> linarith [h'.1, h'.2]

theorem pinsker_pt {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : q = 0 → p = 0) :
    (p - q) ^ 2 ≤ ((2 * p + 4 * q) / 3) * (p * Real.log (p / q) - p + q) ∧
      0 ≤ p * Real.log (p / q) - p + q := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp; constructor <;> nlinarith [sq_nonneg q]
  have hq' : 0 < q := lt_of_le_of_ne hq (fun h => hp'.ne' (hac h.symm))
  have h := log_lower (div_pos hp' hq')
  have e : (5 * (p / q) ^ 2 - 4 * (p / q) - 1) / (2 * (p / q) ^ 2 + 4 * (p / q))
      = (5 * p ^ 2 - 4 * p * q - q ^ 2) / (p * (2 * p + 4 * q)) := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  have h1 : (p - q) ^ 2 ≤ ((2 * p + 4 * q) / 3) * (p * Real.log (p / q) - p + q) := by nlinarith
  refine ⟨h1, ?_⟩
  have hpos : 0 < (2 * p + 4 * q) / 3 := by positivity
  exact nonneg_of_mul_nonneg_right (le_trans (sq_nonneg _) h1) hpos

/-- Pinsker: for probability vectors P << Q and any test ψ with values in [0,1]. -/
theorem pinsker {X : Type*} [Fintype X] (P Q ψ : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (sP : ∑ x, P x = 1) (sQ : ∑ x, Q x = 1) (hac : ∀ x, Q x = 0 → P x = 0)
    (h0 : ∀ x, 0 ≤ ψ x) (h1 : ∀ x, ψ x ≤ 1) :
    (∑ x, P x * ψ x - ∑ x, Q x * ψ x) ^ 2 ≤ (∑ x, P x * Real.log (P x / Q x)) / 2 := by
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset X)
    (r := fun x => (P x - Q x) * (2 * ψ x - 1)) (f := fun x => (2 * P x + 4 * Q x) / 3)
    (g := fun x => P x * Real.log (P x / Q x) - P x + Q x)
    (fun x _ => by have := hP x; have := hQ x; positivity)
    (fun x _ => (pinsker_pt (hP x) (hQ x) (hac x)).2)
    (fun x _ => by
      refine le_trans ?_ (pinsker_pt (hP x) (hQ x) (hac x)).1
      have : (2 * ψ x - 1) ^ 2 ≤ 1 := by nlinarith [h0 x, h1 x]
      rw [mul_pow]; nlinarith [sq_nonneg (P x - Q x)])
  have e1 : ∑ x, (P x - Q x) * (2 * ψ x - 1) = 2 * (∑ x, P x * ψ x - ∑ x, Q x * ψ x) := by
    have : ∀ x, (P x - Q x) * (2 * ψ x - 1) = 2 * (P x * ψ x) - 2 * (Q x * ψ x) - P x + Q x := by
      intro x; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sP, sQ]; ring
  have e2 : ∑ x, (2 * P x + 4 * Q x) / 3 = 2 := by
    simp only [← sum_div, sum_add_distrib, ← mul_sum, sP, sQ]; norm_num
  have e3 : ∑ x, (P x * Real.log (P x / Q x) - P x + Q x) = ∑ x, P x * Real.log (P x / Q x) := by
    simp only [sum_add_distrib, sum_sub_distrib, sP, sQ]; ring
  rw [e1, e2, e3] at cs
  nlinarith
end HashProofs
#print axioms HashProofs.pinsker
