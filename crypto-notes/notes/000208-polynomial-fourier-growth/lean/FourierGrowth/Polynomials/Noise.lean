import FourierGrowth.Polynomials
import Shared.Probability.Fourier.Noise
/-!
# A polynomial behind noise

Noise multiplies the coefficients at level k by ρ^k. If the absolute values of the new coefficients sum to at most 1,
they can serve as the probabilities with which a parity is chosen. We show that this is a true restatement of
Theorem 1.1 (`noisyNorm_le_one_iff`), and we prove Corollary 6.4.
-/
namespace FourierGrowth
open Finset Cube

variable {ι : Type} {ρ : ℝ}

theorem bitSign_parity (S : Finset ι) (x : ι → Bool) : bitSign (parity S x) = chi S x := by
  simp only [chi, parity, bitSign_bool, prod_ite, prod_const, one_pow, mul_one]
  rcases Nat.even_or_odd (S.filter fun i => x i).card with h | h
  · simp [h.neg_one_pow, Nat.not_odd_iff_even.2 h]
  · simp [h.neg_one_pow, h]

/-- The law of a bit is determined by the mean of its sign. -/
theorem law_bool_eq_iff (μ ν : Law Bool) : μ = ν ↔ μ.ex bitSign = ν.ex bitSign := by
  refine ⟨fun h => by rw [h], fun h => Law.ext' fun φ => ?_⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, φ = fun c => a + b * bitSign c :=
    ⟨(φ false + φ true) / 2, (φ false - φ true) / 2, funext fun c => by cases c <;> simp <;> ring⟩
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, h]

variable [Fintype ι]

/-- On average, noise multiplies the coefficients at level k by ρ^k. -/
theorem ex_addNoise (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (F : (ι → Bool) → ℝ) (x : ι → Bool) :
    (addNoise ρ x).ex F = noiseOp ρ F x := by
  simp only [noiseOp_eq_ex ((abs_of_nonneg h0).trans_le h1), noisy, noisyBit_eq_resample h0 h1, addNoise]

/-! ## Random parities -/

/-- The means of random signed parities are the functions whose coefficients sum to at most 1 in absolute value. -/
theorem sum_abs_coeff_le_one_iff (F : (ι → Bool) → ℝ) : ∑ S, |coeff F S| ≤ 1 ↔
    ∃ choice : Law (Finset ι × Bool), ∀ x, F x = choice.ex fun c => bitSign c.2 * chi c.1 x := by
  classical
  constructor
  · intro small
    -- The set S is chosen with probability |F̂(S)| and with the sign of F̂(S). The rest goes to a random constant.
    let rest (S : Finset ι) : ℝ := if S = ∅ then 1 - ∑ S, |coeff F S| else 0
    let mass (c : Finset ι × Bool) : ℝ := (rest c.1 + |coeff F c.1| + bitSign c.2 * coeff F c.1) / 2
    have sum (S) : mass (S, true) + mass (S, false) = rest S + |coeff F S| := by
      simp only [mass, bitSign_true, bitSign_false]
      ring
    have nonneg : ∀ c, 0 ≤ mass c := by
      rintro ⟨S, b⟩
      have : 0 ≤ rest S := ite_nonneg (sub_nonneg.2 small) le_rfl
      cases b <;> simp only [mass, bitSign_true, bitSign_false] <;>
        linarith [le_abs_self (coeff F S), neg_abs_le (coeff F S)]
    refine ⟨.ofMass mass nonneg (by simp [Fintype.sum_prod_type, sum, sum_add_distrib, rest]), fun x => ?_⟩
    rw [Law.ex_ofMass, Fintype.sum_prod_type, ← sum_coeff_mul_chi F x]
    refine sum_congr rfl fun S _ => ?_
    simp only [Fintype.sum_bool, mass, bitSign_true, bitSign_false]
    ring
  · rintro ⟨choice, mean⟩
    calc ∑ S, |coeff F S| ≤ ∑ S, choice.ex fun c => |bitSign c.2 * if c.1 = S then 1 else 0| := by
          rw [funext mean]
          simp only [coeff_ex, coeff_const_mul, coeff_chi]
          exact sum_le_sum fun S _ => choice.abs_ex_le _
      _ = 1 := by simp [← Law.ex_sum, apply_ite abs]

/-- The noisy norm of (-1)^f is at most 1 exactly when the noisy `f` is a random parity. -/
theorem noisyNorm_le_one_iff (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (f : (ι → Bool) → Bool) : noisyNorm ρ (plusMinus f) ≤ 1 ↔
    ∃ choice : Law (Finset ι × Bool),
      ∀ x, (addNoise ρ x).map f = choice.map fun (S, negate) => parity S x ^^ negate := by
  have norm : noisyNorm ρ (plusMinus f) = ∑ S, |coeff (noiseOp ρ (plusMinus f)) S| := by
    simp only [noisyNorm, coeff_noiseOp, abs_mul, abs_pow, abs_of_nonneg h0]
  rw [norm, sum_abs_coeff_le_one_iff]
  simp only [law_bool_eq_iff, Law.ex_map, bitSign_xor, bitSign_parity, ← ex_addNoise h0 h1, mul_comm (chi _ _)]
  rfl

/-- **Behind enough noise, a polynomial is exactly a random parity.** -/
theorem noisy_polynomial_is_random_parity : NoisyPolynomialIsRandomParity := fun _ _ _ _ f hd hf =>
  (noisyNorm_le_one_iff (rho_pos hd).le (rho_le_one hd) f).1 (hf.noisyNorm_le_one hd)

/-! ## Small bias plus noise -/

/-- The error of an ε-biased string with noise is at most ε times the part of the norm above level zero. -/
theorem IsBiased.error_le {ε : ℝ} {X : Law (ι → Bool)} (hX : IsBiased ε X) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (F : (ι → Bool) → ℝ) :
    |(X.bind (addNoise ρ)).ex F - (unif _).ex F| ≤ ε * (noisyNorm ρ F - |(unif _).ex F|) := by
  classical
  simp only [Law.ex_bind, ex_addNoise h0 h1, noiseOp, noisyNorm, Law.ex_sum, Law.ex_const_mul]
  rw [← add_sum_erase _ _ (mem_univ ∅), ← add_sum_erase _ _ (mem_univ ∅), show X.ex (chi ∅) = 1 from X.ex_const 1]
  simp only [card_empty, pow_zero, one_mul, mul_one, coeff_empty, add_sub_cancel_left, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hS => ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg h0, mul_comm]
  exact mul_le_mul_of_nonneg_right (hX S (nonempty_iff_ne_empty.2 (ne_of_mem_erase hS)))
    (mul_nonneg (pow_nonneg h0 _) (abs_nonneg _))

/-- **Corollary 6.4.** -/
theorem small_bias_plus_noise : SmallBiasPlusNoise := by
  intro K _ n d f hd hf ε X hε hX
  refine (hX.error_le (rho_pos hd).le (rho_le_one hd) _).trans (mul_le_mul_of_nonneg_left ?_ hε)
  rw [abs_of_nonneg (ex_zeroOne_nonneg f _)]
  exact (hf.upper_levels_le hd).trans (min_le_left _ _)

end FourierGrowth
