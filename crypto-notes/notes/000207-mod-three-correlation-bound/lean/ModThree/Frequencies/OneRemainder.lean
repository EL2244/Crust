import ModThree.Frequencies.Three

/-! # Testing for one remainder (end of Section 3) -/

noncomputable section

namespace ModThree

open Finset Real
open scoped BigOperators

variable {n : ℕ}

/-- The test is the real part of a wave of frequency `1 / 3`. -/
theorem test_eq_re (w r : ℕ) : (if w ≡ r [MOD 3] then 1 else -1 / 2 : ℝ) = (e (1 / 3 * w) * e (-r / 3)).re := by
  have := bitSign_modEq_three w r
  by_cases m : w ≡ r [MOD 3] <;> simp only [m, decide_true, decide_false, bit_true, bit_false, bitSign_one, bitSign_zero,
    ite_true, ite_false] at this ⊢ <;> linarith

/-- The correlation with the test is the real part of the correlation with the wave, turned by `e(-r / 3)`. -/
theorem testCorrelation_eq (P : (Fin n → Bool) → ZMod 2) (r : ℕ) :
    testCorrelation P r = |((𝔼 x, bitSign (P x) * e (1 / 3 * weight x)) * e (-r / 3)).re| := by
  simp only [testCorrelation, neg_one_pow_val, test_eq_re, expect_mul, mul_assoc, Complex.re_expect, Complex.re_ofReal_mul]

theorem testCorrelation_le (P : (Fin n → Bool) → ZMod 2) (r : ℕ) : testCorrelation P r ≤ correlation P (1 / 3) := by
  rw [testCorrelation_eq, correlation_eq]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_e, mul_one])

theorem re_e (t : ℝ) : ((e t).re : ℂ) = (e t + e (-t)) / 2 := by
  have h := e_div_two (2 * t)
  have h' := e_div_two (-(2 * t))
  rw [mul_neg, cos_neg, sin_neg, show -(2 * t) / 2 = -t by ring] at h'
  rw [show 2 * t / 2 = t by ring] at h
  rw [h', h, Complex.add_re, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im]
  push_cast
  ring

/-- The test is the mean of the waves of frequencies `1 / 3` and `-1 / 3`. The digit of Step 4 follows the first, and the
second is far from the multiple of `1 / D` that it cancels. -/
theorem one_remainder : OneRemainder := fun n D r hD four => by
  refine ⟨fun P hP => (testCorrelation_le P r).trans ((counting_mod_three n D hD (by omega)).1 P hP), ?_⟩
  obtain ⟨a, double⟩ : ∃ a, D = 2 * 2 ^ a := by
    obtain ⟨_ | a, rfl⟩ := hD
    exacts [by omega, ⟨a, pow_succ' _ _⟩]
  have pos := Nat.two_pow_pos a
  have coprime : D % 3 ≠ 0 := by
    rw [double]
    clear pos double
    induction a <;> omega
  obtain ⟨j, t, unit, eq⟩ : ∃ j t : ℤ, (t = 1 ∨ t = -1) ∧ D = 3 * j + t := ⟨(D + 1) / 3, (D + 1) % 3 - 1, by omega, by omega⟩
  obtain ⟨s, rounded⟩ := rounding pos
    (fun x : Fin n → Bool => ((if weight x ≡ r [MOD 3] then 1 else -1 / 2 : ℝ) : ℂ)) fun x => -j * weight x
  refine ⟨fun x => digit (2 ^ a) (s + -j * weight x), fun x y same => digit_congr pos ?_, ?_, ?_⟩
  · subst double
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_natCast_iff' _ _ _).2 same]
  · simpa only [cast_weight, mul_sum] using (degree_digit a s fun _ : Fin n => -j).mono (by omega : _ ≤ D / 2)
  have large : (4 : ℝ) ≤ D := by exact_mod_cast four
  have real : (D : ℝ) = 3 * j + t := by exact_mod_cast eq
  have split (w : ℕ) : ((if w ≡ r [MOD 3] then 1 else -1 / 2 : ℝ) : ℂ) * e ((-j * w : ℤ) / (2 * (2 ^ a : ℕ))) =
      e (-r / 3) / 2 * e (t / (3 * D) * w) + e (r / 3) / 2 * e ((t / (3 * D) - 2 / 3) * w) := by
    have frequency : (-j * w : ℤ) / (2 * (2 ^ a : ℕ)) = (t / (3 * D) - 1 / 3 : ℝ) * w := by
      rw [show (2 * (2 ^ a : ℕ) : ℝ) = D by exact_mod_cast double.symm]
      push_cast
      field_simp
      rw [real]
      ring
    rw [test_eq_re, ← e_add, re_e, frequency, add_div, add_mul]
    simp only [div_mul_eq_mul_div, ← e_add]
    ring_nf
  have near : |cos (π * (t / (3 * D)))| = cos (π / (3 * D)) := by
    have := (cos_pos_of_le_one (angle_small (t := 3 * D) (by linarith))).le
    rcases unit with rfl | rfl <;>
      simp only [Int.cast_neg, Int.cast_one, neg_div, mul_neg, cos_neg, mul_one_div, abs_of_nonneg this]
  have far : |cos (π * (t / (3 * D) - 2 / 3))| ≤ cos (π / 4) := by
    have small : |(t / (3 * D) : ℝ)| ≤ 1 / 12 := by
      rw [abs_div, show |(t : ℝ)| = 1 by rcases unit with rfl | rfl <;> simp, abs_of_pos (by linarith)]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    obtain ⟨low, high⟩ := abs_le.1 small
    rw [show π * (t / (3 * D) - 2 / 3) = π * (t / (3 * D) + 1 / 3) - π by ring, cos_sub_pi, abs_neg,
      abs_of_pos (cos_pi_mul_pos (abs_lt.2 ⟨by linarith, by linarith⟩))]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  have two := norm_sub_norm_le (𝔼 x : Fin n → Bool, e (-r / 3) / 2 * e (t / (3 * D) * weight x))
    (-𝔼 x : Fin n → Bool, e (r / 3) / 2 * e ((t / (3 * D) - 2 / 3) * weight x))
  simp only [norm_neg, sub_neg_eq_add, ← expect_add_distrib, ← split] at two
  simp only [← mul_expect, norm_mul, norm_div, norm_e, Complex.norm_two, norm_mean_wave, Fintype.card_fin, near] at two
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_expect, Complex.norm_real, norm_eq_abs] at rounded
  simp only [testCorrelation, neg_one_pow_val, mul_comm (bitSign _)]
  refine le_trans ?_ rounded
  have := pow_le_pow_left₀ (abs_nonneg _) far n
  calc _ = 2 / π * (1 / 2 * cos (π / (3 * D)) ^ n - 1 / 2 * cos (π / 4) ^ n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The mean of a wave with its phase, when each bit has its own frequency. -/
theorem mean_wave (θ : Fin n → ℝ) :
    𝔼 x : Fin n → Bool, e (∑ i, θ i * bit (x i)) = (∏ i, cos (π * θ i) : ℝ) * e ((∑ i, θ i) / 2) := by
  have one (t : ℝ) : ∑ b : Bool, e (t * bit b) = 2 * (cos (π * t) : ℝ) * e (t / 2) := by
    have h := re_e (t / 2)
    rw [e_div_two, Complex.add_re, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero,
      ← e_div_two] at h
    rw [h, mul_div_cancel₀ _ two_ne_zero, add_mul, ← e_add, ← e_add]
    simp
  simp only [e_sum, sum_div, Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum fun i b => e (θ i * bit b), one,
    prod_mul_distrib, Complex.ofReal_prod]
  simp
  field_simp

/-- The XOR of the bits in `S` moves their frequency from `1 / 3` to `1 / 3 + 1 / 2`. -/
theorem bitSign_eq_e (S : Finset (Fin n)) (x : Fin n → Bool) :
    (bitSign (∑ i ∈ S, bit (x i) : ZMod 2) * e (1 / 3 * weight x) : ℂ) =
      e (∑ i, (if i ∈ S then 5 / 6 else 1 / 3) * bit (x i)) := by
  have one (b : Bool) : (bitSign (bit b : ZMod 2) : ℂ) = e (1 / 2 * bit b) := by cases b <;> simp [← e_half]
  simp only [bitSign_sum, Complex.ofReal_prod, one, ← e_sum, ← e_add, cast_weight, mul_sum]
  congr 1
  rw [← Fintype.sum_ite_mem S, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> ring

/-- For the XOR of all `6k + 3` bits the mean is imaginary. For the XOR of all but one it is real. -/
theorem one_remainder_at_degree_one : OneRemainderAtDegreeOne := fun n six => by
  obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 2 + 1 := ⟨n / 6, by omega⟩
  have mean (S : Finset (Fin (6 * k + 2 + 1))) : testCorrelation (fun x => ∑ i ∈ S, bit (x i)) 0 =
      cos (π / 6) ^ #S * (1 / 2) ^ #Sᶜ * |(e ((5 / 6 * #S + 1 / 3 * #Sᶜ) / 2)).re| := by
    have five : cos (π * (5 / 6)) = -cos (π / 6) := by rw [← cos_pi_sub]; ring_nf
    have pos : 0 ≤ cos (π / 6) := by rw [cos_pi_div_six]; positivity
    simp only [testCorrelation_eq, bitSign_eq_e, mean_wave]
    simp only [apply_ite (fun t => cos (π * t)), prod_ite, sum_ite, prod_const, sum_const, filter_mem_eq_inter, univ_inter,
      filter_notMem_eq_sdiff, ← compl_eq_univ_sdiff, five, mul_one_div, cos_pi_div_three, Nat.cast_zero, neg_zero,
      zero_div, e_zero, mul_one, Complex.re_ofReal_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg pos, nsmul_eq_mul]
    norm_num [mul_comm, div_eq_mul_inv]
  refine ⟨fun P hP => ?_, fun x => ∑ i ∈ {0}ᶜ, bit (x i), .sum fun i _ => hasCubeDegreeLE_bit i, ?_⟩
  · obtain ⟨g, rfl⟩ := (Function.factorsThrough_iff P).1 hP
    have shift (S : Finset (Fin (6 * k + 2 + 1))) (same : ∀ x, g (weight x % 2) = g 0 + ∑ i ∈ S, bit (x i)) :
        testCorrelation (g ∘ fun x : Fin (6 * k + 2 + 1) → Bool => weight x % 2) 0 =
          testCorrelation (fun x => ∑ i ∈ S, bit (x i)) 0 := by
      simp only [testCorrelation, neg_one_pow_val, Function.comp, same, bitSign_add, mul_assoc, ← mul_expect, abs_mul,
        abs_bitSign, one_mul]
    by_cases constant : g 1 = g 0
    · rw [shift ∅ fun x => by rcases Nat.mod_two_eq_zero_or_one (weight x) with h | h <;> simp [h, constant], mean]
      rw [card_empty, pow_zero, one_mul, compl_empty, card_univ, Fintype.card_fin]
      exact mul_le_of_le_one_right (by positivity) ((Complex.abs_re_le_norm _).trans_eq (norm_e _))
    · have other : g 1 = g 0 + 1 := by revert constant; generalize g 1 = b, g 0 = a; revert a b; decide
      rw [shift univ fun x => by
          rw [← cast_weight, ← ZMod.natCast_mod]
          rcases Nat.mod_two_eq_zero_or_one (weight x) with h | h <;> simp [h, other],
        mean, compl_univ, card_empty, card_univ, Fintype.card_fin,
        e_congr (t := k / 2 + 1 / 2 / 2) (2 * k + 1) (by push_cast; ring), e_add, e_natCast_div_two, e_div_two,
        mul_one_div, cos_pi_div_two, sin_pi_div_two]
      rcases neg_one_pow_eq_or ℂ k with h | h <;> simp [h]
  · rw [mean, compl_compl, card_compl, card_singleton, Fintype.card_fin, Nat.add_sub_cancel,
      e_congr (t := k / 2) (2 * k + 1) (by push_cast; ring), e_natCast_div_two]
    rcases neg_one_pow_eq_or ℂ k with h | h <;> simp [h] <;> ring

end ModThree
