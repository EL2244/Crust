import SumOfPermutations.Divergence.Clock
import Shared.Probability.Concentration.Jensen
import Shared.Probability.Concentration.Chebyshev

/-!
# Inequalities for the divergence

A relative error `ζ` in a probability adds about `ζ² / 2` to the divergence (Lemma 7.1). The last section expands the
function `ψ` of Proposition 12.4 to second order.
-/

noncomputable section
namespace SumOfPermutations
open Finset
open Real (exp log)

variable {ι : Type*} {S : Finset ι}

/-! ## Weighted sums of squares -/

/-- The Cauchy–Schwarz inequality with weights. -/
theorem weighted_inner_le {m a b : ι → ℝ} {A B : ℝ} (hm : ∀ i, 0 ≤ m i) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∑ i ∈ S, m i * a i ^ 2 ≤ A ^ 2) (hb : ∑ i ∈ S, m i * b i ^ 2 ≤ B ^ 2) : ∑ i ∈ S, m i * (a i * b i) ≤ A * B := by
  have nonneg (f : ι → ℝ) (i : ι) (_ : i ∈ S) : 0 ≤ m i * f i ^ 2 := mul_nonneg (hm i) (sq_nonneg _)
  refine le_of_sq_le_sq ?_ (mul_nonneg hA hB)
  rw [mul_pow]
  exact (sum_sq_le_sum_mul_sum_of_sq_le_mul S (nonneg a) (nonneg b) fun _ _ => le_of_eq (by ring)).trans
    (mul_le_mul ha hb (sum_nonneg (nonneg b)) (sq_nonneg _))

/-- The triangle inequality with weights. -/
theorem weighted_add_le {m a b : ι → ℝ} {A B : ℝ} (hm : ∀ i, 0 ≤ m i) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∑ i ∈ S, m i * a i ^ 2 ≤ A ^ 2) (hb : ∑ i ∈ S, m i * b i ^ 2 ≤ B ^ 2) :
    ∑ i ∈ S, m i * (a i + b i) ^ 2 ≤ (A + B) ^ 2 := by
  have expand (i : ι) : m i * (a i + b i) ^ 2 = m i * a i ^ 2 + 2 * (m i * (a i * b i)) + m i * b i ^ 2 := by ring
  simp only [expand, sum_add_distrib, ← mul_sum]
  linarith [weighted_inner_le hm hA hB ha hb]

/-! ## Lemma 7.1 -/

theorem sub_log_le {ζ : ℝ} (h : -(1 / 6) ≤ ζ) : ζ - log (1 + ζ) ≤ 0.6 * ζ ^ 2 := by
  rcases le_total 0 ζ with sign | sign
  · linarith [Real.sub_sq_div_two_le_log_one_add sign, sq_nonneg ζ]
  have pos : 0 < 1 + ζ := by linarith
  have inverse : (1 + ζ)⁻¹ ≤ 1 - ζ + 1.2 * ζ ^ 2 := by
    rw [← one_div, div_le_iff₀ pos]
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg ζ)]
  linarith [Real.sub_inv_div_two_le_log pos (by linarith)]

/-- The hypothesis of Lemma 7.1 at one point: `r` has the same support as `p`, and is at least `5/6` of it. -/
def Comparable (p r : ℝ) : Prop := p = 0 ∧ r = 0 ∨ 0 < p ∧ 5 / 6 * p ≤ r

theorem Comparable.pos {p r : ℝ} (h : Comparable p r) (hp : 0 < p) : 0 < r := by
  rcases h with h | h <;> linarith [h.1, h.2]

theorem Comparable.nonneg {p r : ℝ} (h : Comparable p r) : 0 ≤ r := by
  rcases h with h | h <;> linarith [h.1, h.2]

/-- **Lemma 7.1.** -/
theorem divergence_le_chi {p r : ι → ℝ} (h : ∀ i ∈ S, Comparable (p i) (r i)) :
    ∑ i ∈ S, p i * log (p i / r i) + ∑ i ∈ S, r i - ∑ i ∈ S, p i ≤ 0.6 * ∑ i ∈ S, (r i - p i) ^ 2 / p i := by
  rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hp, hr⟩ | ⟨hp, hr⟩ := h i hi
  · simp [hp, hr]
  have bound := sub_log_le (ζ := r i / p i - 1) (by linarith [(le_div_iff₀ hp).2 hr])
  rw [add_sub_cancel] at bound
  rw [← inv_div (r i), Real.log_inv]
  calc _ = p i * (r i / p i - 1 - log (r i / p i)) := by field_simp; ring
    _ ≤ p i * (0.6 * (r i / p i - 1) ^ 2) := mul_le_mul_of_nonneg_left bound hp.le
    _ = _ := by field_simp

/-- One term of `χ(r, p)²`, when `p` is at least `0.95 m` and the error is at most `m err`. -/
theorem chi_term_le {p r m err : ℝ} (hm : 0 ≤ m) (large : p = 0 ∨ 0.95 * m ≤ p) (near : |r - p| ≤ m * err) :
    (r - p) ^ 2 / p ≤ m * err ^ 2 / 0.95 := by
  by_cases zero : p = 0
  · rw [zero, div_zero]
    positivity
  have large := large.resolve_left zero
  rw [div_le_div_iff₀ (lt_of_le_of_ne (by linarith) (Ne.symm zero)) (by norm_num), ← sq_abs]
  linarith [pow_le_pow_left₀ (abs_nonneg _) near 2, mul_le_mul_of_nonneg_left large (mul_nonneg hm (sq_nonneg err))]

/-- The means of a bounded function under `p` and under `r` differ by at most its bound times `χ(r, p)`. -/
theorem sum_sub_mul_le_chi {p r f : ι → ℝ} {χ c : ℝ} (nonneg : ∀ i, 0 ≤ p i) (h : ∀ i ∈ S, Comparable (p i) (r i))
    (total : ∑ i ∈ S, p i = 1) (hχ : 0 ≤ χ) (chi : ∑ i ∈ S, (r i - p i) ^ 2 / p i ≤ χ ^ 2) (hc : 0 ≤ c)
    (bound : ∀ i, |f i| ≤ c) : ∑ i ∈ S, p i * f i - ∑ i ∈ S, r i * f i ≤ χ * c := by
  have inner := weighted_inner_le (S := S) (a := fun i => (p i - r i) / p i) (b := f) nonneg hχ hc
  rw [← sum_sub_distrib]
  refine le_of_eq_of_le (sum_congr rfl fun i hi => ?_) (inner (le_of_eq_of_le (sum_congr rfl fun i hi => ?_) chi) ?_)
  · obtain ⟨hp, hr⟩ | ⟨hp, -⟩ := h i hi
    · simp [hp, hr]
    · field_simp
  · obtain ⟨hp, -⟩ | ⟨hp, -⟩ := h i hi
    · simp [hp]
    · field_simp
      ring
  · calc _ ≤ ∑ i ∈ S, p i * c ^ 2 :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sq_le_sq.2 ((bound i).trans (le_abs_self c))) (nonneg i)
      _ = _ := by rw [← sum_mul, total, one_mul]

/-! ## The chance of losing a race -/

/-- `ψ(τ)` is at least half the variance times `τ²`, up to terms of higher order. -/
theorem le_log_ex_exp {ν : Law ι} {f : ι → ℝ} {c τ : ℝ} (hτ : 0 ≤ τ) (hc : 0 ≤ c) (bound : ∀ i, |f i - ν.ex f| ≤ c) :
    ν.variance f / 2 * τ ^ 2 - c ^ 3 / 2 * τ ^ 3 - c ^ 4 / 8 * τ ^ 4 ≤ log (ν.ex fun i => exp (-τ * (f i - ν.ex f))) := by
  set φ := ν.ex fun i => exp (-τ * (f i - ν.ex f))
  set y := ν.variance f / 2 * τ ^ 2 with hy
  have taylor {x b : ℝ} (h : |x| ≤ b) : 1 + x + x ^ 2 / 2 - b ^ 3 / 2 ≤ exp x := by
    have cube := pow_le_pow_left₀ (abs_nonneg x) h 3
    rcases le_total 0 x with sign | sign
    · linarith [Real.quadratic_le_exp_of_nonneg sign, pow_nonneg (abs_nonneg x) 3]
    rw [abs_of_nonpos sign] at cube
    rcases le_total x (-1) with far | near
    · linarith [Real.add_one_le_exp x, mul_le_mul_of_nonneg_left far (sq_nonneg x)]
    have series := (abs_le.1 (Real.exp_bound (abs_le.2 ⟨near, by linarith⟩) (n := 3) (by norm_num))).1
    norm_num [sum_range_succ, Nat.factorial, abs_of_nonpos sign] at series
    linarith [pow_nonneg (neg_nonneg.2 sign) 3]
  have centered : (ν.ex fun i => f i - ν.ex f) = 0 := by rw [Law.ex_sub, Law.ex_const, sub_self]
  have one : 1 ≤ φ := le_trans (by rw [Law.ex_const_mul, centered, mul_zero, Real.exp_zero]) (ν.jensen_exp _)
  have second : 1 + y - (τ * c) ^ 3 / 2 ≤ φ := by
    refine le_trans (le_of_eq ?_) (ν.ex_mono fun i => taylor (b := τ * c) ?_)
    · rw [Law.ex_sub, Law.ex_add, Law.ex_add, Law.ex_const_mul, centered]
      simp only [Law.ex_const, mul_pow, Law.ex_div_const, Law.ex_const_mul, hy, Law.variance]
      ring
    · rw [abs_mul, abs_neg, abs_of_nonneg hτ]
      exact mul_le_mul_of_nonneg_left (bound i) hτ
  have y_nonneg : 0 ≤ y := by have := ν.variance_nonneg f; positivity
  have y_le : y ≤ c ^ 2 / 2 * τ ^ 2 := by
    have : ν.variance f ≤ c ^ 2 := ν.ex_le_const fun i => sq_le_sq.2 ((bound i).trans (le_abs_self c))
    rw [hy]; gcongr
  have tangent : log (1 + y) - log φ ≤ (τ * c) ^ 3 / 2 :=
    (Real.log_sub_log_le (by linarith) (by linarith)).trans ((div_le_iff₀ (by linarith)).2
      (le_trans (by linarith) (le_mul_of_one_le_right (by positivity) one)))
  linarith [Real.sub_sq_div_two_le_log_one_add y_nonneg, pow_le_pow_left₀ y_nonneg y_le 2]

/-- For a runner with the random rate `f`, the mean logarithm of the chance to be still running when the clock rings. -/
theorem IsClock.le_ex_log {η c : ℝ} {clock : Law ℝ} (h : IsClock η clock) {ν : Law ι} {f : ι → ℝ} (hc : 0 ≤ c) (fine : η ≤ c)
    (small : c ≤ 1 / 200) (bound : ∀ i, |f i - ν.ex f| ≤ c) :
    ν.variance f - ν.ex f - 49 * c ^ 3 ≤ clock.ex fun τ => log (ν.ex fun i => exp (-(τ * f i))) := by
  have shift (τ : ℝ) :
      log (ν.ex fun i => exp (-(τ * f i))) = log (ν.ex fun i => exp (-τ * (f i - ν.ex f))) - ν.ex f * τ := by
    simp only [show ∀ i, -τ * (f i - ν.ex f) = -(τ * f i) + ν.ex f * τ from fun _ => by ring, Real.exp_add, Law.ex_mul_const]
    rw [Real.log_mul (ν.ex_pos fun _ => Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, add_sub_cancel_right]
  have main := clock.ex_mono_support fun τ hτ => le_log_ex_exp (h.nonneg τ hτ) hc bound
  simp only [Law.ex_sub, Law.ex_const_mul] at main
  rw [clock.ex_congr shift, Law.ex_sub, Law.ex_const_mul _ (ν.ex f) fun τ => τ, h.mean]
  have variance : ν.variance f ≤ c ^ 2 := ν.ex_le_const fun i => sq_le_sq.2 ((bound i).trans (le_abs_self c))
  have third := mul_le_mul_of_nonneg_left (h.moment_le 3) (pow_nonneg hc 3)
  have fourth := mul_le_mul_of_nonneg_left (h.moment_le 4) (pow_nonneg hc 4)
  norm_num [Nat.factorial] at third fourth
  linarith [mul_le_mul_of_nonneg_left h.le_sq (ν.variance_nonneg f), mul_le_mul fine variance (ν.variance_nonneg f) hc,
    mul_le_mul_of_nonneg_left small (pow_nonneg hc 3), pow_nonneg hc 3]

end SumOfPermutations
