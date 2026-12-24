import Shared.Probability.Fourier.Abelian
import ShamirLeakage.Background.RandomPoly
import ShamirLeakage.Definitions.Relations

/-! # Fourier analysis on a prime field -/

noncomputable section

namespace ShamirLeakage

open Finset Polynomial ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

theorem corr_eq_mean (ψ : ZMod p → ℂ) (P : (ZMod p)[X]) : corr ψ P = 𝔼 x ∼ unif (ZMod p), ψ x * e (-P.eval x) :=
  expect_eq_mean _

theorem productMean_eq_mean (I : Finset (ZMod p)) (k : ℕ) (ψ : ZMod p → ZMod p → ℂ) :
    productMean I k ψ = 𝔼 f ∼ randomPoly (ZMod p) k, ∏ z ∈ I, ψ z (f.eval z) := by
  simp only [productMean, expect_eq_mean, randomPoly, law, cex_map, eval_finsetSum, eval_monomial]

export AddChar (map_zero_eq_one map_add_eq_mul map_sum_eq_prod map_neg_eq_conj)

theorem norm_e_le (x : ZMod p) : ‖e x‖ ≤ 1 := by simp

theorem e_mul_e_neg (x : ZMod p) : e x * e (-x) = 1 := by simp [← map_add_eq_mul]

theorem sum_e_mul (y : ZMod p) : ∑ ξ, e (ξ * y) = if y = 0 then (p : ℂ) else 0 := by
  simpa [e] using AddChar.sum_mulShift y (ZMod.isPrimitive_stdAddChar p)

/-- A character of the polynomials of degree less than `k` has mean zero, unless it is trivial. -/
theorem mean_e_eq_zero {k : ℕ} {Ξ : (ZMod p)[X] → ZMod p} (add : ∀ f g, Ξ (f + g) = Ξ f + Ξ g) {w : (ZMod p)[X]}
    (hw : w ∈ degreeLT (ZMod p) k) (ne : Ξ w ≠ 0) : 𝔼 f ∼ randomPoly (ZMod p) k, e (Ξ f) = 0 := by
  have shifted := mean_shift hw fun f => e (Ξ f)
  simp only [add, map_add_eq_mul, cex_mul_const] at shifted
  by_contra h
  exact ne (ZMod.stdAddChar_eq_one_iff.1 ((mul_eq_left₀ h).1 shifted))

/-- The Fourier coefficient at the frequency `ξ`. -/
def fourier (φ : ZMod p → ℂ) (ξ : ZMod p) : ℂ := AddChar.coeff φ (e.mulShift ξ)

theorem fourier_eq_mean (φ : ZMod p → ℂ) (ξ : ZMod p) : fourier φ ξ = 𝔼 x ∼ unif (ZMod p), φ x * e (-(ξ * x)) := by
  simp only [fourier, AddChar.coeff_eq_cex, AddChar.mulShift_apply, map_neg_eq_conj]

theorem fourier_inversion (φ : ZMod p → ℂ) (y : ZMod p) : ∑ ξ, fourier φ ξ * e (ξ * y) = φ y :=
  ((ZMod.isPrimitive_stdAddChar p).sum_comp_mulShift fun χ => AddChar.coeff φ χ * χ y).trans (AddChar.sum_coeff_mul φ y)

theorem parseval (φ : ZMod p → ℂ) : ∑ ξ, ‖fourier φ ξ‖ ^ 2 = (unif (ZMod p)).ex fun x => ‖φ x‖ ^ 2 :=
  ((ZMod.isPrimitive_stdAddChar p).sum_comp_mulShift fun χ => ‖AddChar.coeff φ χ‖ ^ 2).trans (AddChar.parseval φ)

theorem sum_sq_fourier_le_one {φ : ZMod p → ℂ} (h : ∀ x, ‖φ x‖ ≤ 1) : ∑ ξ, ‖fourier φ ξ‖ ^ 2 ≤ 1 :=
  (parseval φ).trans_le (Law.ex_le_const _ fun x => pow_le_one₀ (norm_nonneg _) (h x))

/-- The inner product of `u`, shifted by `y`, with `v`. -/
def crossCorr (u v : ZMod p → ℂ) (y : ZMod p) : ℂ := 𝔼 x ∼ unif (ZMod p), u (x + y) * conj (v x)

theorem mean_add_left (x : ZMod p) (φ : ZMod p → ℂ) : 𝔼 y ∼ unif (ZMod p), φ (x + y) = 𝔼 y ∼ unif (ZMod p), φ y := by
  rw [← cex_map _ (x + ·) φ]
  exact congrArg (Law.cex · φ) (law_add_left x)

theorem fourier_crossCorr (u v : ZMod p → ℂ) (ξ : ZMod p) :
    fourier (crossCorr u v) ξ = fourier u ξ * conj (fourier v ξ) := by
  simp only [fourier_eq_mean, crossCorr, conj_cex, ← cex_mul_const]
  simp only [← cex_const_mul]
  rw [cex_comm, eq_comm, cex_comm]
  refine mean_congr fun x _ => (mean_add_left x _).symm.trans (mean_congr fun y _ => ?_)
  simp only [map_mul, ← map_neg_eq_conj, neg_neg, mul_add, neg_add, map_add_eq_mul]
  linear_combination u (x + y) * conj (v x) * e (-(ξ * y)) * e_mul_e_neg (ξ * x)

/-- The Fourier series of a cross-correlation has no sea of small terms. -/
theorem sum_fourier_crossCorr_le_one {u v : ZMod p → ℂ} (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ x, ‖v x‖ ≤ 1) :
    ∑ ξ, ‖fourier (crossCorr u v) ξ‖ ≤ 1 := by
  have : ∑ ξ, 2 * ‖fourier (crossCorr u v) ξ‖ ≤ ∑ ξ, (‖fourier u ξ‖ ^ 2 + ‖fourier v ξ‖ ^ 2) :=
    sum_le_sum fun ξ _ => by
      rw [fourier_crossCorr, norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖fourier u ξ‖ - ‖fourier v ξ‖)]
  rw [← mul_sum, sum_add_distrib] at this
  linarith [sum_sq_fourier_le_one hu, sum_sq_fourier_le_one hv]

theorem norm_corr_le {ψ : ZMod p → ℂ} {K : ℝ} (h : ∀ x, ‖ψ x‖ ≤ K) (P : (ZMod p)[X]) : ‖corr ψ P‖ ≤ K := by
  rw [corr_eq_mean]
  exact norm_mean_le_const fun x => by simpa using h x

end ShamirLeakage
