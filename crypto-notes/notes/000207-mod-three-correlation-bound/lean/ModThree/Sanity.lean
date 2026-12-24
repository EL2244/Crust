import ModThree.Circuits
import ModThree.Blocks.Majority

/-! # Tests of the definitions -/

noncomputable section

namespace ModThree

open Finset Filter
open scoped BigOperators

/-- Some polynomial attains the best correlation. -/
theorem bestCorrelation_attained (n d : ℕ) :
    ∃ P : (Fin n → Bool) → ZMod 2, HasCubeDegreeLE P d ∧ correlation P (1 / 3) = bestCorrelation n d := by
  have : Nonempty {P : (Fin n → Bool) → ZMod 2 // HasCubeDegreeLE P d} := ⟨_, .const 0⟩
  obtain ⟨P, best⟩ := exists_eq_ciSup_of_finite
    (f := fun P : {P : (Fin n → Bool) → ZMod 2 // HasCubeDegreeLE P d} => correlation P.1 (1 / 3))
  exact ⟨P, P.2, best⟩

theorem card_blue {D : ℕ} (pos : 0 < D) (n : ℕ) : Nat.card {x : Fin n → Bool // Blue n D (weight x)} =
    ∑ w ∈ range (n + 1), if digit D (w - (n + 2 - D) / 2) ≠ 0 then n.descFactorial w / w.factorial else 0 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter_weight (Blue n D)]
  simp only [blue_iff pos, Fintype.card_fin, Nat.choose_eq_descFactorial_div_factorial]

/-- Figure 1: on six bits with `D = 2`, there are 28 blue inputs. -/
theorem figure_one : Nat.card {x : Fin 6 → Bool // Blue 6 2 (weight x)} = 28 := by
  rw [card_blue (by norm_num)]
  decide +kernel

/-- Figure 1: the five leading blocks have the ranks 1, 6, 14, 6 and 1. -/
theorem figure_one_ranks :
    [0, 1, 2, 3, 4].map (fun j => ((inclusionMatrix (Fin 6) (ZMod 2) j (j + 2)).rank : ℤ)) = [1, 6, 14, 6, 1] := by
  simp only [List.map]
  rw [rank_inclusionMatrix_compl (j := 3) (k := 3 + 2) (j' := 1) (k' := 1 + 2) rfl rfl,
    rank_inclusionMatrix_compl (j := 4) (k := 4 + 2) (j' := 0) (k' := 0 + 2) rfl rfl]
  repeat rw [wilson (by decide) (by decide)]
  decide +kernel

/-- Figure 2: on 100 bits with `D = 4`, the blue stripes hold about 49.98% of the inputs. -/
theorem figure_two : 100000 * Nat.card {x : Fin 100 → Bool // Blue 100 4 (weight x)} / 2 ^ 100 = 49978 := by
  rw [card_blue (by norm_num)]
  decide +kernel

/-! ## Correlation -/

/-- A constant has correlation `2⁻ⁿ` with counting modulo 3. -/
theorem correlation_const (n : ℕ) : correlation (fun _ : Fin n → Bool => 0) (1 / 3) = (1 / 2) ^ n := by
  have := norm_mean_wave (ι := Fin n) (1 / 3)
  rw [mul_one_div, Real.cos_pi_div_three, Fintype.card_fin, abs_of_pos (by norm_num)] at this
  simpa [correlation] using this

/-- The converse of `imbalance_le_correlation`: if the output is 1 about equally often on the three remainders, the
correlation is small. -/
theorem correlation_le_imbalance {n : ℕ} (P : (Fin n → Bool) → ZMod 2) (q : ℝ) : correlation P (1 / 3) ≤
    (1 / 2) ^ n + 2 * ∑ r ∈ range 3, |(dens {x | P x = 1 ∧ weight x ≡ r [MOD 3]} : ℝ) - q| := by
  have third : Real.cos (Real.pi * (2 / 3)) = -(1 / 2) := by rw [← Real.cos_pi_div_three, ← Real.cos_pi_sub]; ring_nf
  have roots : ∑ r ∈ range 3, e (1 / 3 * r) = 0 := by
    rw [sum_range_succ, sum_range_succ, sum_range_one, Nat.cast_zero, mul_zero, e_zero,
      show (1 / 3 * (1 : ℕ) : ℝ) = 2 / 3 / 2 by norm_num, e_congr (s := 1 / 3 * (2 : ℕ)) (t := -(2 / 3) / 2) 1 (by norm_num),
      e_div_two, e_div_two, mul_neg, Real.cos_neg, Real.sin_neg, third]
    push_cast
    ring
  have split (x : Fin n → Bool) : bitSign (P x) * e (1 / 3 * weight x) = e (1 / 3 * weight x) -
      2 * ∑ r ∈ range 3, (if P x = 1 ∧ weight x ≡ r [MOD 3] then 1 else 0 : ℝ) * e (1 / 3 * r) := by
    rw [sum_eq_single_of_mem (weight x % 3) (mem_range.2 (by omega)) fun r hr ne => by
      rw [ite_eq_right fun h => ne (by have := mem_range.1 hr; have := h.2; unfold Nat.ModEq at this; omega)]; simp,
      ← e_congr (s := 1 / 3 * weight x) (t := 1 / 3 * (weight x % 3 : ℕ)) (weight x / 3 : ℕ) (by
        have : (weight x : ℝ) = (weight x % 3 : ℕ) + 3 * (weight x / 3 : ℕ) := by exact_mod_cast (Nat.mod_add_div _ 3).symm
        rw [Int.cast_natCast]; linarith)]
    obtain h | h : P x = 0 ∨ P x = 1 := by generalize P x = a; revert a; decide
    · simp [h]
    · simp [h, Nat.ModEq]; ring
  have mean : 𝔼 x, bitSign (P x) * e (1 / 3 * weight x) = (𝔼 x : Fin n → Bool, e (1 / 3 * weight x)) -
      2 * ∑ r ∈ range 3, ((dens {x | P x = 1 ∧ weight x ≡ r [MOD 3]} : ℝ) - q : ℝ) * e (1 / 3 * r) := by
    simp only [split, expect_sub_distrib, ← mul_expect, expect_sum_comm, ← expect_mul, ← Complex.ofReal_expect,
      ← dens_eq_expect, Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum, roots, mul_zero, sub_zero]
  rw [correlation_eq, mean, ← correlation_const, correlation_eq]
  refine (norm_sub_le _ _).trans (add_le_add (by simp) ?_)
  rw [norm_mul, Complex.norm_two]
  exact mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun r _ => by
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]) two_pos.le

/-- Each remainder modulo 3 holds a third of the inputs, up to `2⁻ⁿ`. So the guess "no" is right two times in three. -/
theorem share_of_remainder (n r : ℕ) :
    |(dens {x : Fin n → Bool | weight x ≡ r [MOD 3]} : ℝ) - 1 / 3| ≤ 2 / 3 * (1 / 2) ^ n := by
  have small := Complex.abs_re_le_norm ((𝔼 x : Fin n → Bool, e (1 / 3 * weight x)) * e (-r / 3))
  rw [norm_mul, norm_e, mul_one, norm_mean_wave, mul_one_div, Real.cos_pi_div_three, Fintype.card_fin,
    abs_of_pos (a := (1 / 2 : ℝ)) (by norm_num), expect_mul, Complex.re_expect] at small
  have share : (dens {x : Fin n → Bool | weight x ≡ r [MOD 3]} : ℝ) =
      𝔼 x : Fin n → Bool, (1 / 3 + 2 / 3 * (e (1 / 3 * weight x) * e (-r / 3)).re) := by
    rw [dens_eq_expect]
    refine expect_congr rfl fun x _ => ?_
    have test := bitSign_modEq_three (weight x) r
    generalize (e (1 / 3 * weight x) * e (-r / 3)).re = t at test ⊢
    by_cases m : weight x ≡ r [MOD 3] <;> simp [m] at test ⊢ <;> linarith
  rw [share, expect_add_distrib, ← mul_expect, Fintype.expect_const, add_sub_cancel_left, abs_mul,
    abs_of_pos (a := (2 / 3 : ℝ)) (by norm_num)]
  gcongr

/-- The test whether 3 divides the weight has a large correlation. -/
theorem correlation_of_test (n : ℕ) :
    1 / 2 - 2 * (1 / 2) ^ n ≤ correlation (fun x : Fin n → Bool => bit (weight x ≡ 0 [MOD 3])) (1 / 3) := by
  have imbalance := imbalance_le_correlation (fun x : Fin n → Bool => bit (weight x ≡ 0 [MOD 3])) 0 1
  have one (w : ℕ) : (bit (w ≡ 0 [MOD 3]) : ZMod 2) = 1 ↔ w ≡ 0 [MOD 3] := by
    by_cases m : w ≡ 0 [MOD 3] <;> simp [m]
  have never (w : ℕ) : ¬(w ≡ 0 [MOD 3] ∧ w ≡ 1 [MOD 3]) := by unfold Nat.ModEq; omega
  simp only [one, and_self, never, filter_false, dens_empty, NNRat.cast_zero, sub_zero, correlation_const] at imbalance
  linarith [(abs_le.1 (share_of_remainder n 0)).1, (abs_le.1 imbalance).2]

/-! ## Circuits -/

/-- One XOR gate computes parity. -/
theorem parity_by_one_gate (n : ℕ) : Complexity.InSizeDepth (.andOrMod 2) (parity (ι := Fin n)) 1 1 :=
  (Complexity.inSizeDepth_dvd 2 (fun _ => true) true).congr fun x => by
    rw [parity, weight_eq_card, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not, Nat.odd_iff]
    omega

/-- Smolensky's theorem follows from `ConstantDepth`: counting modulo 3 is not in `AC⁰[2]`. -/
theorem mod_three_notMem : {x : List Bool | x.count true ≡ 0 [MOD 3]} ∉ Complexity.AC0Mod 2 := fun mem => by
  obtain ⟨c, hard⟩ := constant_depth _ mem
  have large : ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧ 3 ≤ n / Real.log n ^ c := by growth
  obtain ⟨n, hard, four, three⟩ := (hard.and large).exists
  have test : bit ∘ Complexity.atLength {x : List Bool | x.count true ≡ 0 [MOD 3]} n =
      fun x : Fin n → Bool => (bit (weight x ≡ 0 [MOD 3]) : ZMod 2) := funext fun x => congrArg bit <|
    decide_eq_decide.2 (iff_of_eq (congrArg (· ≡ 0 [MOD 3]) ((Complexity.countOnes_eq_card x).trans (weight_eq_card x).symm)))
  have small : Real.exp (-n / Real.log n ^ c) ≤ 1 / 4 := by
    rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (n / Real.log n ^ c : ℝ)]
  have tail : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) four
  linarith [correlation_of_test n, test ▸ hard]

/-! ## The quantity `r(f)`, and parity -/

/-- Nothing is gained by declaring that `f` has degree `D` if it already has. -/
theorem gain_eq_zero {ι K : Type} [Fintype ι] [Field K] {D : ℕ} {f : (ι → Bool) → Bool}
    (hf : HasCubeDegreeLE (fun x => (bit (f x) : K)) D) : gain K D f = 0 := by
  have same (t : ℤ) : G K D f t = V ι K t := sup_eq_left.2 <| by
    rintro _ ⟨v, hv, rfl⟩
    rcases lt_or_ge (t - D) 0 with neg | nonneg
    · obtain rfl : v = 0 := by simpa [V_of_neg neg] using hv
      simp
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le nonneg
      rw [hm, V_natCast] at hv
      rw [show t = (D + m : ℕ) by omega, V_natCast]
      exact hf.mul hv
  exact (iSup_congr fun t => by rw [same, sub_self, zero_div]).trans ciSup_const

/-- Theorem 6.1 needs `2 ≠ 0`: modulo 2, parity is a polynomial of degree 1. -/
theorem degree_parity (n : ℕ) : HasCubeDegreeLE (fun x : Fin n → Bool => (bit (parity x) : ZMod 2)) 1 :=
  (counting_in_binary n 2 ⟨1, rfl⟩).1 _ fun x y same => by
    simp only [parity, Nat.odd_iff, show weight x % 2 = weight y % 2 from same]

/-- Theorem 6.2 needs a lower bound on `n`: on two bits, the sum of the bits equals parity three times in four. -/
theorem real_advantage_on_two_bits : HasCubeDegreeLE (fun x : Fin 2 → Bool => (weight x : ℝ)) 1 ∧
    dens {x : Fin 2 → Bool | (weight x : ℝ) = bit (parity x)} = 3 / 4 := by
  refine ⟨(HasDegreeLEIn.sum (I := univ) fun i _ => hasCubeDegreeLE_bit i).congr fun x => (cast_weight x).symm, ?_⟩
  simp only [← natCast_bit (R := ℝ), Nat.cast_inj, weight_eq_card, parity]
  decide +kernel

end ModThree
