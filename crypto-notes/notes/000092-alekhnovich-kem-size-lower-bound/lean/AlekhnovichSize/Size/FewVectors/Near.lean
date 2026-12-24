import Shared.Probability.Basic
import Shared.LinearAlgebra.Estimates

/-! # Equality up to a factor -/

noncomputable section
namespace AlekhnovichSize.FewVectors
open Finset Real

/-- `x = e^(±Δ) y`. -/
def Near (Δ x y : ℝ) : Prop := ∃ d, |d| ≤ Δ ∧ x = exp d * y

namespace Near
variable {ι : Type} {Δ Δ' γ x x' y y' z : ℝ} {f g : ι → ℝ}

theorem refl (x : ℝ) : Near 0 x x := ⟨0, by simp, by simp⟩

theorem mono (h : Near Δ x y) (le : Δ ≤ Δ') : Near Δ' x y := h.imp fun _ h => ⟨h.1.trans le, h.2⟩

theorem nonneg : Near Δ x y → 0 ≤ Δ := fun ⟨d, h, _⟩ => (abs_nonneg d).trans h

theorem symm : Near Δ x y → Near Δ y x := fun ⟨d, h, e⟩ => ⟨-d, by rwa [abs_neg], by rw [e, ← mul_assoc, ← exp_add]; simp⟩

theorem trans : Near Δ x y → Near Δ' y z → Near (Δ + Δ') x z := fun ⟨d, h, e⟩ ⟨d', h', e'⟩ =>
  ⟨d + d', (abs_add_le ..).trans (add_le_add h h'), by rw [e, e', exp_add, mul_assoc]⟩

theorem mul : Near Δ x y → Near Δ' x' y' → Near (Δ + Δ') (x * x') (y * y') := fun ⟨d, h, e⟩ ⟨d', h', e'⟩ =>
  ⟨d + d', (abs_add_le ..).trans (add_le_add h h'), by rw [e, e', exp_add]; ring⟩

theorem prod (s : Finset ι) (h : ∀ i, Near Δ (f i) (g i)) : Near (#s * Δ) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  choose d le eq using h
  exact ⟨∑ i ∈ s, d i, (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => le i).trans_eq (by simp)),
    by simp only [eq, exp_sum, prod_mul_distrib]⟩

theorem le (h : Near Δ x y) (y0 : 0 ≤ y) : x ≤ exp Δ * y := by
  obtain ⟨d, h, rfl⟩ := h
  exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (abs_le.1 h).2) y0

theorem ge (h : Near Δ x y) (y0 : 0 ≤ y) : exp (-Δ) * y ≤ x := by
  obtain ⟨d, h, rfl⟩ := h
  exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (abs_le.1 h).1) y0

theorem of_le (Δ0 : 0 ≤ Δ) (y0 : 0 ≤ y) (lo : exp (-Δ) * y ≤ x) (hi : x ≤ exp Δ * y) : Near Δ x y := by
  rcases y0.eq_or_lt with rfl | y0
  · exact ⟨0, by simpa, by linarith⟩
  have pos : 0 < x / y := div_pos (lt_of_lt_of_le (by positivity) lo) y0
  refine ⟨log (x / y), ?_, by rw [exp_log pos, div_mul_cancel₀ _ y0.ne']⟩
  rw [abs_le, le_log_iff_exp_le pos, log_le_iff_le_exp pos, le_div_iff₀ y0, div_le_iff₀ y0]
  exact ⟨lo, hi⟩

theorem of_abs_sub_le (y0 : 0 ≤ y) (γ0 : 0 ≤ γ) (half : γ ≤ 1 / 2) (h : |x - y| ≤ γ * y) : Near (2 * γ) x y := by
  rw [abs_le] at h
  refine of_le (by linarith) y0 ?_ ?_
  · linarith [mul_le_mul_of_nonneg_right (exp_neg_two_mul_le_one_sub γ0 half) y0]
  · linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (2 * γ)) y0]

theorem sum (s : Finset ι) (Δ0 : 0 ≤ Δ) (g0 : ∀ i, 0 ≤ g i) (h : ∀ i, Near Δ (f i) (g i)) :
    Near Δ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  refine of_le Δ0 (sum_nonneg fun i _ => g0 i) ?_ ?_ <;> rw [mul_sum]
  exacts [sum_le_sum fun i _ => (h i).ge (g0 i), sum_le_sum fun i _ => (h i).le (g0 i)]

theorem const_mul (h : Near Δ x y) (c : ℝ) : Near Δ (c * x) (c * y) := by simpa using (refl c).mul h

theorem add (h : Near Δ x y) (h' : Near Δ x' y') (y0 : 0 ≤ y) (y0' : 0 ≤ y') : Near Δ (x + x') (y + y') :=
  of_le h.nonneg (add_nonneg y0 y0') (by linarith [h.ge y0, h'.ge y0']) (by linarith [h.le y0, h'.le y0'])

/-- If two laws agree on every outcome up to a factor, then so do independent samples from them, on every event. -/
theorem pr_iid {X : Type} [Fintype X] {μ ν : Law X} (h : ∀ a, Near Δ (μ.mass a) (ν.mass a)) (m : ℕ) (E : (Fin m → X) → Prop) :
    Near (m * Δ) ((μ.iid (Fin m)).pr E) ((ν.iid (Fin m)).pr E) := by
  classical
  rw [Law.pr_eq_sum, Law.pr_eq_sum]
  refine sum _ (mul_nonneg m.cast_nonneg (h μ.nonempty.some).nonneg) (Law.mass_nonneg _) fun a => ?_
  simpa only [Law.mass_pi, card_univ, Fintype.card_fin] using prod univ fun j => h (a j)

end Near
end AlekhnovichSize.FewVectors
