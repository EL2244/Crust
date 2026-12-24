import Shared.Probability.Fourier.Bias
import Shared.Probability.Fourier.Degree
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Subspaces

/-! # The level-1 inequality and Chang's lemma -/

noncomputable section

open Finset

namespace Cube

variable {Ω ι κ : Type*} [Fintype ι] {B : Type} [BitType B] [Finite B] [Nonempty B]

theorem ex_exp_linear_le (c : ι → ℝ) :
    ((unif (ι → B)).ex fun x => Real.exp (∑ i, c i * bitSign (x i))) ≤ Real.exp ((∑ i, c i ^ 2) / 2) := by
  obtain ⟨b⟩ := ‹Nonempty B›
  simp only [sum_div, Real.exp_sum]
  rw [ex_unif_prod fun i (b : B) => Real.exp (c i * bitSign b)]
  refine prod_le_prod₀ (fun i _ => Law.ex_nonneg _ _ fun _ => (Real.exp_pos _).le) fun i _ => ?_
  rw [BitType.ex_unif _ b, bitSign_bitNot, mul_neg, ← Real.cosh_eq]
  exact (Real.cosh_le_exp_half_sq _).trans_eq (by rw [mul_pow, bitSign_sq, mul_one])

/-- The level-1 inequality, for independent uniform bits `X ω i` on any probability space. -/
theorem sum_sq_correlation_le {μ : Law Ω} {X : Ω → ι → B} (hX : μ.map X = unif (ι → B)) {f : Ω → ℝ}
    (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ 1) :
    ∑ i, (μ.ex fun ω => f ω * bitSign (X ω i)) ^ 2 ≤ 2 * μ.ex f ^ 2 * Real.log (1 / μ.ex f) := by
  rcases (μ.ex_nonneg f h0).eq_or_lt with zero | pos
  · have (i : ι) : (μ.ex fun ω => f ω * bitSign (X ω i)) = 0 :=
      (μ.ex_congr_support fun ω hω => by rw [(μ.ex_eq_zero_iff h0).1 zero.symm ω hω, zero_mul]).trans (μ.ex_const 0)
    simp [this, ← zero]
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, ∀ i, (μ.ex fun ω => f ω * bitSign (X ω i)) = c i * μ.ex f :=
    ⟨_, fun _ => (div_mul_cancel₀ _ pos.ne').symm⟩
  have mgf := ex_exp_linear_le (B := B) c
  rw [← hX, Law.ex_map] at mgf
  have linear : (μ.ex fun ω => f ω * ∑ i, c i * bitSign (X ω i)) = (∑ i, c i ^ 2) * μ.ex f := by
    simp only [mul_sum, mul_left_comm (f _), Law.ex_sum, Law.ex_const_mul, hc, sum_mul, sq, mul_assoc]
  simp only [hc, mul_pow, ← sum_mul]
  generalize ∑ i, c i ^ 2 = V at mgf linear ⊢
  have tangent (ω : Ω) (y : ℝ) : f ω * y + f ω * (1 - V) ≤ Real.exp y * Real.exp (-V) := by
    rw [← Real.exp_add]
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y + -V)) (h0 ω),
      mul_le_of_le_one_left (Real.exp_pos (y + -V)).le (h1 ω)]
  have mean := μ.ex_mono fun ω => tangent ω (∑ i, c i * bitSign (X ω i))
  rw [Law.ex_add, linear, Law.ex_mul_const, Law.ex_mul_const] at mean
  have small : μ.ex f ≤ Real.exp (V / 2 + -V) := by
    rw [Real.exp_add]
    linarith [mul_le_mul_of_nonneg_right mgf (Real.exp_pos (-V)).le]
  rw [one_div, Real.log_inv]
  linarith [mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp pos).2 small) (sq_nonneg (μ.ex f))]

/-- The level-1 inequality: a function into `[0, 1]` of mean `α` has weight at most `2 α² ln(1/α)` at level 1. -/
theorem level_one_inequality {f : (ι → B) → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    levelWeight f 1 ≤ 2 * (unif (ι → B)).ex f ^ 2 * Real.log (1 / (unif (ι → B)).ex f) := by
  simpa only [levelWeight_one, coeff, chi_singleton] using sum_sq_correlation_le (Law.map_id (unif (ι → B))) h0 h1

/-- Linearly independent parities of uniform bits are independent and uniform. -/
theorem law_dotProduct_of_linearIndependent [Fintype κ] {y : κ → ι → ZMod 2} (h : LinearIndependent (ZMod 2) y) :
    (law fun (x : ι → ZMod 2) k => y k ⬝ᵥ x) = unif (κ → ZMod 2) := Law.eq_unif_of_bias_eq_zero fun z hz => by
  refine (Law.bias_map_mulVec _ (Matrix.of y) z).trans ((bias_unif _).trans (ite_eq_right fun e => hz (funext ?_)))
  refine Fintype.linearIndependent_iff.1 h z (Eq.trans (funext fun i => ?_) e)
  simp [Matrix.vecMul, dotProduct]

variable {f : (ι → ZMod 2) → ℝ}

theorem sum_coeffAt_sq_le_of_linearIndependent [Fintype κ] {y : κ → ι → ZMod 2} (h : LinearIndependent (ZMod 2) y)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∑ k, coeffAt f (y k) ^ 2 ≤ 2 * (unif (ι → ZMod 2)).ex f ^ 2 * Real.log (1 / (unif (ι → ZMod 2)).ex f) :=
  sum_sq_correlation_le (law_dotProduct_of_linearIndependent h) h0 h1

/-- Chang's lemma: if `f` maps into `[0, 1]` and has mean `α`, the frequencies with coefficients of size at least `θ α`
span at most `2 ln(1/α) / θ²` dimensions. -/
theorem chang (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (pos : 0 < (unif (ι → ZMod 2)).ex f) {θ : ℝ} (θ0 : 0 < θ) :
    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {y | θ * (unif (ι → ZMod 2)).ex f ≤ |coeffAt f y|}) : ℝ) ≤
      2 * Real.log (1 / (unif (ι → ZMod 2)).ex f) / θ ^ 2 := by
  obtain ⟨T, large, span, indep⟩ := exists_linearIndependent (ZMod 2) {y | θ * (unif (ι → ZMod 2)).ex f ≤ |coeffAt f y|}
  have := Fintype.ofFinite T
  have dim := finrank_span_eq_card indep
  rw [Subtype.range_coe, span] at dim
  have main := (sum_le_sum fun (y : T) (_ : y ∈ univ) => (pow_le_pow_left₀ (mul_pos θ0 pos).le (large y.2) 2).trans_eq
    (sq_abs (coeffAt f y))).trans (sum_coeffAt_sq_le_of_linearIndependent indep h0 h1)
  rw [sum_const, card_univ, nsmul_eq_mul] at main
  rw [dim, le_div_iff₀ (pow_pos θ0 2)]
  exact le_of_mul_le_mul_left (by linarith) (pow_pos pos 2)

end Cube
