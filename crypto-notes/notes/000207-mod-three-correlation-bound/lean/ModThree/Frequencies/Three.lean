import ModThree.Frequencies.EveryFrequency
import Shared.LinearAlgebra.Numerical
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Concentration.Hoeffding

/-! # Counting modulo 3 (Theorem 1.1 and its consequences) -/

noncomputable section

namespace ModThree

open Finset Real
open scoped BigOperators

variable {n d D : ℕ}

/-- Since 3 does not divide `D`, the multiples of `1 / D` miss `1 / 3` by `1 / 3D`. -/
theorem mismatch_third (hD : D.isPowerOfTwo) : mismatch D (1 / 3) = 1 / (3 * D) := by
  have pos : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_isPowerOfTwo hD
  have coprime : D % 3 ≠ 0 := by
    obtain ⟨a, rfl⟩ := hD
    clear pos
    induction a <;> omega
  obtain ⟨j, s, unit, eq⟩ : ∃ j s : ℤ, (s = 1 ∨ s = -1) ∧ D = 3 * j + s := ⟨(D + 1) / 3, (D + 1) % 3 - 1, by omega, by omega⟩
  have eq : (D : ℝ) = 3 * j + s := by exact_mod_cast eq
  have unit : |(s : ℝ)| = 1 := by rcases unit with rfl | rfl <;> simp
  obtain ⟨low, high⟩ := abs_le.1 unit.le
  rw [mismatch_eq, (round_eq_iff (n := j)).2 ⟨by linarith, by linarith⟩,
    show (1 / 3 - j / D : ℝ) = s / (3 * D) by field_simp; linarith, abs_div, unit, abs_of_pos (by linarith)]

theorem cos_le_exp {t : ℝ} (small : |t| ≤ 1) : cos t ≤ exp (-(t ^ 2 / 2)) := by
  have taylor := (abs_le.1 (cos_bound small)).2
  rw [show |t| ^ 4 = (t ^ 2) ^ 2 by rw [← sq_abs t]; ring] at taylor
  have : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 small
  calc cos t ≤ (-(t ^ 2 / 4) + 1) ^ 2 := by nlinarith only [taylor, sq_nonneg (t ^ 2)]
    _ ≤ exp (-(t ^ 2 / 4)) ^ 2 := pow_le_pow_left₀ (by linarith) (add_one_le_exp _) 2
    _ = _ := by rw [sq, ← exp_add]; ring_nf

theorem exp_le_cos {t : ℝ} (small : |t| ≤ 1) : exp (-t ^ 2) ≤ cos t := by
  have : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 small
  exact le_trans (le_of_eq (by ring_nf))
    ((exp_neg_two_mul_le_one_sub (x := t ^ 2 / 2) (by positivity) (by linarith)).trans one_sub_sq_div_two_le_cos)

theorem angle_small {t : ℝ} (large : 4 ≤ t) : |π / t| ≤ 1 := by
  rw [abs_of_pos (by positivity), div_le_one (by positivity)]
  exact pi_le_four.trans large

/-- **Theorem 1.1** is the case `θ = 1 / 3` of Theorem 3.1. -/
theorem counting_mod_three : CountingModThree := fun n D hD two_le => by
  obtain ⟨upper, lower⟩ := every_frequency n D (1 / 3) hD two_le
  rw [mismatch_third hD, mul_one_div] at upper lower
  refine ⟨upper, ?_, lower⟩
  have small : |π / (3 * D)| ≤ 1 := angle_small (by norm_cast; omega)
  refine (pow_le_pow_left₀ (cos_pos_of_le_one small).le (cos_le_exp small) n).trans_eq ?_
  rw [← exp_nat_mul]
  ring_nf

/-! ## The best correlation at each degree -/

theorem le_bestCorrelation {P : (Fin n → Bool) → ZMod 2} (hP : HasCubeDegreeLE P d) :
    correlation P (1 / 3) ≤ bestCorrelation n d :=
  le_ciSup (f := fun P : {P : (Fin n → Bool) → ZMod 2 // HasCubeDegreeLE P d} => correlation P.1 (1 / 3))
    (Set.finite_range _).bddAbove ⟨P, hP⟩

theorem bestCorrelation_le {γ : ℝ} (h : ∀ P : (Fin n → Bool) → ZMod 2, HasCubeDegreeLE P d → correlation P (1 / 3) ≤ γ) :
    bestCorrelation n d ≤ γ :=
  have : Nonempty {P : (Fin n → Bool) → ZMod 2 // HasCubeDegreeLE P d} := ⟨_, .const 0⟩
  ciSup_le fun P => h P.1 P.2

/-- Counting is optimal up to `π / 2` at each degree `d`. -/
theorem counting_is_nearly_optimal : CountingIsNearlyOptimal := fun n d => by
  obtain ⟨a, P, modulus, counts, degree, best⟩ := symmetric_is_nearly_optimal n d (1 / 3)
  exact ⟨a, P, modulus, counts, degree, bestCorrelation_le best⟩

/-- Both bounds of Theorem 1.1 apply to every degree from `D / 2` to `D - 1`. -/
theorem best_correlation_climbs_in_steps : BestCorrelationClimbsInSteps := fun n d D hD above below => by
  obtain ⟨upper, -, P, -, degree, lower⟩ := counting_mod_three n D hD (by omega)
  exact ⟨lower.trans (le_bestCorrelation (degree.mono (by omega))), bestCorrelation_le fun Q hQ => upper Q (hQ.mono (by omega))⟩

/-- Compare the upper bound below `D` with the lower bound from `D` on. -/
theorem best_correlation_jumps : BestCorrelationJumps := fun n D hD two_le => by
  have before := (best_correlation_climbs_in_steps n (D - 1) D hD (by omega) (by omega)).2
  have double : (2 * D).isPowerOfTwo := hD.elim fun a power => ⟨a + 1, by rw [power, pow_succ']⟩
  refine le_trans ?_ (best_correlation_climbs_in_steps n D (2 * D) double (by omega) le_rfl).1
  have small : |π / (3 * (2 * D : ℕ))| ≤ 1 := angle_small (by norm_cast; omega)
  have pos : (0 : ℝ) < D := by positivity
  have ratio : (0 : ℝ) ≤ n / D ^ 2 := by positivity
  calc _ ≤ 2 / π * exp (n / (4 * D ^ 2)) * exp (-(π ^ 2 / 18) * (n / D ^ 2)) :=
        mul_le_mul_of_nonneg_left (before.trans (counting_mod_three n D hD two_le).2.1) (by positivity)
    _ ≤ 2 / π * exp (-(π / (3 * (2 * D : ℕ))) ^ 2) ^ n := by
        rw [mul_assoc, ← exp_add, ← exp_nat_mul]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
        rw [show (n / (4 * D ^ 2) : ℝ) = 1 / 4 * (n / D ^ 2) by ring,
          show (n * -(π / (3 * (2 * D : ℕ))) ^ 2 : ℝ) = -(π ^ 2 / 36) * (n / D ^ 2) by push_cast; ring]
        nlinarith [mul_le_mul_of_nonneg_right (show 9 ≤ π ^ 2 by nlinarith [pi_gt_three]) ratio]
    _ ≤ _ := by have := exp_le_cos small; gcongr

/-- Theorem 1.1 for any degree `d`, by way of the power of two with `d < D ≤ 2d`. -/
theorem correlation_le_exp {P : (Fin n → Bool) → ZMod 2} (pos : 1 ≤ d) (hP : HasCubeDegreeLE P d) :
    correlation P (1 / 3) ≤ exp (-(1 / 8) * (n / d ^ 2)) := by
  obtain ⟨D, hD, above, below⟩ := exists_powerOfTwo pos
  obtain ⟨upper, exponential, -⟩ := counting_mod_three n D hD (by omega)
  refine (upper P (hP.mono (by omega))).trans (exponential.trans (exp_le_exp.2 ?_))
  have below : (D : ℝ) ≤ 2 * d := by exact_mod_cast below
  have : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have := pi_gt_three.le
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  calc (1 / 8 * (n / d ^ 2) : ℝ) = 3 ^ 2 / 18 * (n / (2 * d) ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- The best correlation is `exp (-Θ(n / d²))`, since `cos t` lies between `exp (-t²)` and `exp (-t² / 2)` for small `t`. -/
theorem order_of_best_correlation : OrderOfBestCorrelation := fun n d pos range => by
  refine ⟨?_, bestCorrelation_le fun P => correlation_le_exp pos⟩
  obtain ⟨D, hD, above, below⟩ := exists_powerOfTwo pos
  refine le_trans ?_ (best_correlation_climbs_in_steps n d D hD above below).1
  have small : |π / (3 * D)| ≤ 1 := angle_small (by norm_cast; omega)
  have above : (d : ℝ) ≤ D := by exact_mod_cast above.le
  have pos : (0 : ℝ) < d := by exact_mod_cast pos
  have range : (1 : ℝ) ≤ n / d ^ 2 := (one_le_div (by positivity)).2 (by exact_mod_cast range)
  have constant : exp (-(1 / 2)) ≤ 2 / π := by numerical
  have : π ≤ 18 / 5 := by numerical
  have angle : n * (π / (3 * D)) ^ 2 ≤ 36 / 25 * (n / d ^ 2) :=
    calc _ ≤ (n * (18 / 5 / (3 * d)) ^ 2 : ℝ) := by gcongr
      _ = _ := by ring
  calc _ ≤ exp (-(1 / 2)) * exp (-(π / (3 * D)) ^ 2) ^ n := by rw [← exp_nat_mul, ← exp_add, exp_le_exp]; linarith
    _ ≤ _ := by have := exp_le_cos small; gcongr

/-- Theorem 1.1 for `n = 10⁶` and `D = 32`, evaluated by interval arithmetic. -/
theorem million_bits : MillionBits := fun d low high => by
  obtain ⟨upper, exponential, P, -, degree, lower⟩ := counting_mod_three 1000000 32 ⟨5, rfl⟩ (by norm_num)
  simp only [Nat.cast_ofNat] at upper exponential lower
  constructor
  · calc _ ≤ 2 / π * (1 - (π / (3 * 32)) ^ 2 / 2) ^ 1000000 := by numerical
      _ ≤ 2 / π * cos (π / (3 * 32)) ^ 1000000 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by numerical) one_sub_sq_div_two_le_cos _) (by numerical)
      _ ≤ _ := lower.trans (le_bestCorrelation (degree.mono low))
  · exact bestCorrelation_le fun Q hQ => (upper Q (hQ.mono high)).trans (exponential.trans (by numerical))

/-! ## Deciding whether the weight has a given remainder -/

/-- The sign of the test whether `w` is `r` modulo 3 is a constant plus the real part of a wave of frequency `1 / 3`. -/
theorem bitSign_modEq_three (w r : ℕ) :
    bitSign (bit (w ≡ r [MOD 3]) : ZMod 2) = 1 / 3 - 4 / 3 * (e (1 / 3 * w) * e (-r / 3)).re := by
  have third : cos (π * (2 / 3)) = -(1 / 2) := by rw [← cos_pi_div_three, ← cos_pi_sub]; ring_nf
  obtain ⟨j, s, small, eq⟩ : ∃ j s : ℤ, (s = 0 ∨ s = 1 ∨ s = -1) ∧ w = r + 3 * j + s :=
    ⟨(w - r + 1) / 3, (w - r + 1) % 3 - 1, by omega, by omega⟩
  have real : (w : ℝ) = r + 3 * j + s := by exact_mod_cast eq
  rw [← e_add, e_congr (t := 2 / 3 * s / 2) j (by linarith), e_div_two, Complex.add_re, Complex.mul_I_re,
    Complex.ofReal_re, Complex.ofReal_im]
  simp only [show w ≡ r [MOD 3] ↔ s = 0 by unfold Nat.ModEq; omega]
  rcases small with rfl | rfl | rfl <;> norm_num [third]

/-- So a polynomial that does not correlate with that wave can profit only from the constant. -/
theorem nearly_useless_at_low_degree : NearlyUselessAtLowDegree := fun n D r P hD two_le hP => by
  have small : |((𝔼 x, bitSign (P x) * e (1 / 3 * weight x)) * e (-r / 3)).re| ≤ cos (π / (3 * D)) ^ n := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_e, mul_one, ← correlation_eq]
    exact (counting_mod_three n D hD two_le).1 P hP
  have bias : 𝔼 x, bitSign (P x) ≤ 1 := expect_le univ_nonempty fun x _ => (le_abs_self _).trans_eq (abs_bitSign _)
  have agreement := expect_bitSign_mul P fun x => bit (weight x ≡ r [MOD 3])
  simp only [expect_mul, mul_assoc, Complex.re_expect, Complex.re_ofReal_mul] at small
  simp only [bitSign_modEq_three, mul_sub, mul_left_comm (bitSign _), expect_sub_distrib, ← expect_mul,
    ← mul_expect] at agreement
  linarith [(abs_le.1 small).1]

/-- Small correlation means that the output is 1 about equally often on any two remainders. -/
theorem imbalance_le_correlation (P : (Fin n → Bool) → ZMod 2) (r s : ℕ) :
    |(dens {x | P x = 1 ∧ weight x ≡ r [MOD 3]} : ℝ) - dens {x | P x = 1 ∧ weight x ≡ s [MOD 3]}| ≤
      2 / 3 * (correlation P (1 / 3) + correlation (fun _ : Fin n → Bool => 0) (1 / 3)) := by
  have small (Q : (Fin n → Bool) → ZMod 2) (r : ℕ) :
      |𝔼 x, bitSign (Q x) * (e (1 / 3 * weight x) * e (-r / 3)).re| ≤ correlation Q (1 / 3) := by
    have := Complex.abs_re_le_norm ((𝔼 x, bitSign (Q x) * e (1 / 3 * weight x)) * e (-r / 3))
    rw [norm_mul, norm_e, mul_one, ← correlation_eq] at this
    simpa only [expect_mul, mul_assoc, Complex.re_expect, Complex.re_ofReal_mul] using this
  have share (r : ℕ) : (dens {x | P x = 1 ∧ weight x ≡ r [MOD 3]} : ℝ) = 𝔼 x, ((1 - bitSign (P x)) / 6 +
      1 / 3 * (e (1 / 3 * weight x) * e (-r / 3)).re -
      1 / 3 * (bitSign (P x) * (e (1 / 3 * weight x) * e (-r / 3)).re)) := by
    rw [dens_eq_expect]
    refine expect_congr rfl fun x _ => ?_
    have test := bitSign_modEq_three (weight x) r
    generalize (e (1 / 3 * weight x) * e (-r / 3)).re = t at test ⊢
    obtain h | h : P x = 0 ∨ P x = 1 := by generalize P x = a; revert a; decide
    all_goals by_cases m : weight x ≡ r [MOD 3] <;> simp [h, m] at test ⊢ <;> linarith
  simp only [share, expect_sub_distrib, expect_add_distrib, ← mul_expect]
  have bias := small fun _ => 0
  simp only [bitSign_zero, one_mul, abs_le] at small bias ⊢
  constructor <;> linarith [small P r, small P s, bias r, bias s]

/-- Apply Theorem 1.1 to the polynomial and to a constant. -/
theorem equally_often_on_each_remainder : EquallyOftenOnEachRemainder := fun n D r s P hD two_le hP => by
  have upper := (counting_mod_three n D hD two_le).1
  linarith [imbalance_le_correlation P r s, upper P hP, upper (fun _ => 0) (.const 0)]

/-- Guess that the weight is the number nearest to `n / 2` with the right residue. By Hoeffding's inequality, the guess
is nearly always right. -/
theorem nearly_perfect_at_high_degree : NearlyPerfectAtHighDegree := fun n D r hD => by
  classical
  let central (w : ℕ) := |(n - 2 * w : ℤ)| < D
  let guess (a : ℕ) : ZMod 2 := bit (∃ w, central w ∧ w % D = a ∧ w ≡ r [MOD 3])
  have counts := countsModulo_comp (ι := Fin n) D guess
  have right (w : ℕ) (hw : central w) : guess (w % D) = bit (w ≡ r [MOD 3]) := by
    refine congrArg bit (decide_eq_decide.2 ⟨fun ⟨v, hv, same, three⟩ => ?_, fun three => ⟨w, hw, rfl, three⟩⟩)
    simp only [central, abs_lt] at hv hw
    exact Nat.ModEq.eq_of_abs_lt same (abs_lt.2 (by omega)) ▸ three
  refine ⟨_, counts, by obtain ⟨a, rfl⟩ := hD; exact counts.degree, ?_⟩
  rw [dens_eq_pr, unif_fun, neg_div]
  refine le_trans (Law.pr_mono _ fun x wrong => ?_) (Law.hoeffding_centered_abs (μ := fun _ : Fin n => unif Bool) (S := univ)
    (X := fun _ b => sign b) (c := 1) (by simp [ex_unif_bool]) (by simp) (by simp) (Nat.cast_nonneg D))
  have far : (D : ℝ) ≤ |(n - 2 * weight x : ℝ)| := by exact_mod_cast not_lt.1 (mt (right _) wrong)
  simpa [sign_eq, cast_weight, mul_sum] using far

end ModThree
