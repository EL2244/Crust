import Foundations.Prob.Density
import Foundations.Prob.Tilt
import Foundations.Prob.XorLemma

/-! The statistical XOR lemma, together with the test distinguishing a law with a density from the uniform law. -/

noncomputable section

namespace Pke

open Finset

variable {α Ω : Type} {β : ℝ}

/-- Every function of the first component bounded by 1 has correlation at most `β` with the bit. -/
def Bias (μ : Law (α × F2)) (β : ℝ) : Prop := ∀ f : α → ℝ, (∀ a, |f a| ≤ 1) → |μ.ex fun p => F2.sign p.2 * f p.1| ≤ β

variable [Finite Ω] [Nonempty Ω]

/-- The correlation bound for functions whose absolute value is at most `c`. -/
theorem Bias.abs_ex_le {μ : Law (α × F2)} (h : Bias μ β) {f : α → ℝ} {c : ℝ} (pos : 0 ≤ c) (hf : ∀ a, |f a| ≤ c) :
    |μ.ex fun p => F2.sign p.2 * f p.1| ≤ c * β := by
  rcases pos.eq_or_lt with rfl | pos
  · simp [abs_nonpos_iff.1 (hf _)]
  · have := h (fun a => c⁻¹ * f a) fun a => by
      rw [abs_mul, abs_inv, abs_of_pos pos]
      exact (inv_mul_le_one₀ pos).2 (hf a)
    simp only [mul_left_comm _ c⁻¹, Law.ex_const_mul] at this
    rwa [abs_mul, abs_inv, abs_of_pos pos, inv_mul_le_iff₀ pos] at this

theorem bias_one (μ : Law (α × F2)) : Bias μ 1 := fun f hf =>
  sub_zero (μ.ex _) ▸ μ.abs_ex_sub_const_le fun p => by simpa [abs_mul, F2.abs_sign] using hf p.1

theorem Bias.nonneg {μ : Law (α × F2)} (h : Bias μ β) : 0 ≤ β := (abs_nonneg _).trans (h 0 fun _ => by simp)

/-- Adding independent bits multiplies their biases. -/
theorem Bias.sum {x : Ω → α} {m : Ω → F2} (h : Bias (law fun ω => (x ω, m ω)) β) (n : ℕ) :
    Bias (law fun ω : Fin n → Ω => (fun j => x (ω j), ∑ j, m (ω j))) (β ^ n) := by
  induction n with
  | zero => exact pow_zero β ▸ bias_one _
  | succ n ih =>
    intro f hf
    -- conditioned on the first sample, the remaining ones have correlation at most `β ^ n`
    have := h.abs_ex_le (pow_nonneg h.nonneg n) fun a => ih (fun v => f (Fin.cons a v)) fun _ => hf _
    rw [law_finCons, pow_succ]
    have cons (ω : Ω) (ρ : Fin n → Ω) : (fun j => x (Fin.cons (α := fun _ => Ω) ω ρ j)) =
        Fin.cons (x ω) fun j => x (ρ j) := Fin.comp_cons x ω ρ
    simpa only [law, Law.ex_bind, Law.ex_map, cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, F2.sign_add,
      mul_assoc, Law.ex_const_mul] using this

/-- A bit with small bias is statistically close to a uniform bit drawn independently. -/
theorem Bias.close {x : Ω → α} {m : Ω → F2} (h : Bias (law fun ω => (x ω, m ω)) β) :
    Close β (law fun ω => (x ω, m ω)) (law fun p : Ω × F2 => (x p.1, p.2)) := by
  classical
  intro E
  let χ (p : α × F2) : ℝ := if E p then 1 else 0
  have := h (fun a => (χ (a, 0) - χ (a, 1)) / 2) fun a => by
    simp only [χ]
    split_ifs <;> norm_num
  rw [Law.pr_eq, Law.pr_eq, law_prod, law, Law.ex_map, Law.ex_bind, ← Law.ex_sub]
  refine le_of_eq_of_le (congrArg (|(unif Ω).ex ·|) (funext fun ω => ?_)) this
  change χ (x ω, m ω) - ((unif F2).ex fun b => χ (x ω, b)) = F2.sign (m ω) * ((χ (x ω, 0) - χ (x ω, 1)) / 2)
  rw [ex_unif_F2]
  rcases F2.eq_zero_or_one (m ω) with e | e <;> simp only [e, F2.sign_zero, F2.sign_one] <;> ring

variable [Finite α] [Nonempty α] {x : Ω → α} {Λ : α → ℝ}

/-- When the bit is 1 this is a sample of `x`; otherwise it is a uniform element. -/
def choice (x : Ω → α) (p : F2 × Ω × α) : α := if p.1 = 1 then x p.2.1 else p.2.2

theorem HasDensity.ex_choice (h : HasDensity (law x) Λ) (g : α → F2 → ℝ) :
    ((unif (F2 × Ω × α)).ex fun p => g (choice x p) p.1) = (unif α).ex fun a => 1 / 2 * (g a 0 + Λ a * g a 1) := by
  rw [Law.ex_const_mul, Law.ex_add, ← h, ex_unif_pair, ex_unif_F2, one_div, inv_mul_eq_div]
  simp only [choice, law, ex_unif_pair, Law.ex_map, zero_ne_one, ite_false, ite_true, Law.ex_const]

theorem abs_one_sub_le_sqrt {x : ℝ} (pos : 0 ≤ x) : |1 - x| ≤ 17 / 8 + 17 / 8 * x - 15 / 4 * √x := by
  have := Real.sq_sqrt pos
  exact abs_le.2 ⟨by nlinarith [sq_nonneg (3 * √x - 5)], by nlinarith [sq_nonneg (5 * √x - 3)]⟩

/-- The bit is hidden when the moment of order 5 / 4 of the density is close to 1. -/
theorem HasDensity.bias_choice (h : HasDensity (law x) Λ) (pos : ∀ a, 0 ≤ Λ a)
    (near : ((unif α).ex fun a => Λ a ^ (1 + 1 / 4 : ℝ)) ≤ Real.exp (1 / 64)) :
    Bias (law fun p => (choice x p, p.1)) (1 / 2) := by
  intro f hf
  have mean : (unif α).ex Λ = 1 := by simpa using (h fun _ => 1).symm
  have root := (unif α).one_sub_ex_sqrt_le pos mean (θ := 1 / 4) (by norm_num)
  have exp := Real.exp_bound_div_one_sub_of_interval (x := 1 / 64) (by norm_num) (by norm_num)
  have point (a : α) : |1 / 2 * (F2.sign 0 * f a + Λ a * (F2.sign 1 * f a)) - 0| ≤
      1 / 2 * (17 / 8 + 17 / 8 * Λ a - 15 / 4 * √(Λ a)) := by
    rw [F2.sign_zero, F2.sign_one, show 1 / 2 * (1 * f a + Λ a * (-1 * f a)) - 0 = 1 / 2 * ((1 - Λ a) * f a) by ring,
      abs_mul, abs_mul, abs_of_pos one_half_pos]
    gcongr
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf a)).trans (abs_one_sub_le_sqrt (pos a))
  have := (unif α).abs_ex_sub_le point
  rw [← h.ex_choice fun a b => F2.sign b * f a, Law.ex_const, sub_zero] at this
  simp only [Law.ex_const_mul, Law.ex_sub, Law.ex_add, Law.ex_const, mean] at this
  rw [le_div_iff₀ (by norm_num)] at root exp
  exact this.trans (by linarith)

open Classical in
/-- The error probability of the likelihood test is bounded by the mean of the square root of the density. -/
theorem HasDensity.pr_test_ne (h : HasDensity (law x) Λ) (pos : ∀ a, 0 ≤ Λ a) :
    ((unif (F2 × Ω × α)).pr fun p => (if 1 < Λ (choice x p) then 1 else 0) ≠ p.1) ≤ (unif α).ex fun a => √(Λ a) := by
  rw [Law.pr_eq, h.ex_choice fun a b => if (if 1 < Λ a then (1 : F2) else 0) ≠ b then 1 else 0]
  refine Law.ex_mono _ fun a => ?_
  have root := Real.sqrt_nonneg (Λ a)
  by_cases big : 1 < Λ a
  · have := Real.one_le_sqrt.2 big.le
    simp only [big, ite_true, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, ite_false]
    linarith
  · have : Λ a ≤ √(Λ a) := Real.le_sqrt_of_sq_le (by nlinarith [pos a])
    simp only [big, ite_true, ne_eq, zero_ne_one, not_false_eq_true, not_true_eq_false, ite_false]
    linarith

end Pke
