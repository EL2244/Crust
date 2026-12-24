import Shared.Quantum.Vectors
import Shared.Quantum.Queries.Degree
import Shared.Probability.Fourier.EfronStein

/-! # Low degree and total influence

The entries of the table are now independent, with any laws `μ x`. Degree at most `d` means that the Efron–Stein components
above level `d` vanish, and so it bounds the total influence. -/

noncomputable section
namespace Shared.Quantum
open Finset EfronStein
variable {X ι : Type} [Fintype X] [DecidableEq X] {Y : X → Type} (μ : ∀ x, Law (Y x)) {d : ℕ} {f : (∀ x, Y x) → ℝ}

theorem DegreeIn.component_eq_zero (h : DegreeIn (fun H => H) d f) {S : Finset X} (large : d < S.card) (H : ∀ x, Y x) :
    component μ f S H = 0 := by
  induction h with
  | add _ _ h h' => rw [component_add, h, h', add_zero]
  | @reads f T hT h =>
    have fixed : condEx μ f T = f := funext fun G =>
      ((Law.pi μ).ex_congr fun G' => h _ G fun x hx => piecewise_eq_of_mem _ _ _ hx).trans (Law.ex_const _ _)
    rw [← fixed, component_condEx, ite_eq_right fun sub => not_le.2 large ((card_le_card sub).trans hT)]

theorem degreeIn_iff_component :
    DegreeIn (fun H => H) d f ↔ ∀ S : Finset X, d < S.card → ∀ H, component μ f S H = 0 := by
  refine ⟨fun h _ => h.component_eq_zero μ, fun h => (DegreeIn.sum fun S _ => ?_).congr (sum_component μ f)⟩
  rcases le_or_gt S.card d with small | large
  · exact .reads S small fun _ _ => component_congr μ f
  · exact (DegreeIn.const 0).congr fun H => (h S large H).symm

theorem DegreeIn.sum_influence_le (h : DegreeIn (fun H => H) d f) : ∑ x, influence μ f x ≤ d * (Law.pi μ).variance f := by
  rw [sum_influence, variance_eq, mul_sum, ← sum_erase (a := (∅ : Finset X)) univ (by simp)]
  refine sum_le_sum fun S _ => ?_
  rcases le_or_gt S.card d with small | large
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 small) (weight_nonneg μ f S)
  · simp [weight, h.component_eq_zero μ large]

/-- The mean square change when one entry is drawn again, summed over the entries. -/
theorem DegreeIn.sum_ex_sq_sub_le (h : DegreeIn (fun H => H) d f) :
    (∑ x, (Law.pi μ).ex fun H => (μ x).ex fun y => (f H - f (Function.update H x y)) ^ 2) ≤
      2 * d * (Law.pi μ).ex fun H => f H ^ 2 := by
  have := h.sum_influence_le μ
  simp only [influence_eq_half, ← sum_div, Law.variance_eq] at this
  linarith [mul_nonneg (d.cast_nonneg (α := ℝ)) (sq_nonneg ((Law.pi μ).ex f))]

/-- The same for a vector, such as the state of an algorithm after `d` queries. -/
theorem DegreeIn.sum_ex_normSq_sub_le [Fintype ι] {ψ : (∀ x, Y x) → Ket ι} (h : DegreeIn (fun H => H) d ψ) :
    (∑ x, (Law.pi μ).ex fun H => (μ x).ex fun y => normSq (ψ H - ψ (Function.update H x y))) ≤
      2 * d * (Law.pi μ).ex fun H => normSq (ψ H) := by
  have parts (c : ℂ) : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [normSq, Law.ex_sum]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [parts, Pi.sub_apply, Complex.sub_re, Complex.sub_im, Law.ex_add, sum_add_distrib, mul_add]
  exact add_le_add (((h.apply i).map Complex.re Complex.add_re).sum_ex_sq_sub_le μ)
    (((h.apply i).map Complex.im Complex.add_im).sum_ex_sq_sub_le μ)

end Shared.Quantum
