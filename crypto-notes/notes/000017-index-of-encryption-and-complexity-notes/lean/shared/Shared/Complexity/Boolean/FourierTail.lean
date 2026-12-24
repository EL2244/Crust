import Shared.Complexity.Definitions.BooleanMeasures
import Shared.Complexity.Boolean.Switching
import Shared.Probability.Fourier.Degree

/-!
# The theorem of Linial, Mansour and Nisan

A random restriction turns a small circuit of constant depth into a shallow decision tree, which has low degree, but it
leaves a large set of variables large. So the circuit has little Fourier weight on large sets.
-/

noncomputable section

namespace Complexity

open Finset Cube

variable {ι : Type} [Fintype ι] {s d t : ℕ}

/-- The Fourier degree is at most the depth of a decision tree. -/
theorem HasDecisionTree.degreeLE {f : (ι → Bool) → ℝ} (h : HasDecisionTree f d) : DegreeLE f d := by
  classical
  refine h.induction (P := fun d f => DegreeLE f d) (fun d c S hS => ?_) fun d i f ih S hS => ?_
  · rw [coeff_const, ite_eq_right (by rintro rfl; simp at hS)]
  have split (x : ι → Bool) : f (x i) x = 1 / 2 * (f false x + f true x + chi {i} x * (f false x - f true x)) := by
    rw [chi_singleton]
    cases x i <;> simp <;> ring
  have large : d < (symmDiff {i} S).card := by
    have := card_le_card (s := S.erase i) (t := symmDiff {i} S) fun j hj =>
      mem_union_right _ (mem_sdiff.2 ⟨mem_of_mem_erase hj, mt mem_singleton.1 (ne_of_mem_erase hj)⟩)
    have := pred_card_le_card_erase (s := S) (a := i)
    omega
  simp only [split, coeff_const_mul, coeff_add, coeff_chi_mul, coeff_sub, ih _ _ large, ih _ S (by omega)]
  simp

/-- The weight above the level `t`, after a random restriction. -/
theorem ex_restricted_weight [DecidableEq ι] (f : (ι → Bool) → ℝ) (p : ℝ) (t : ℕ) :
    ((randomRestriction ι p).ex fun ρ => ∑ S : Finset ι with t < S.card, coeff (fun x => f (ρ.fill x)) S ^ 2) =
      ∑ S : Finset ι, coeff f S ^ 2 * (randomSubset ι p).pr fun J => t < (S ∩ J).card := by
  have fill (J : Finset ι) (z x : ι → Bool) : Restriction.fill (fun i => if i ∈ J then none else some (z i)) x = J.piecewise x z :=
    funext fun i => by by_cases h : i ∈ J <;> simp [Restriction.fill, Finset.piecewise, h]
  simp only [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_sum]
  rw [randomRestriction_eq_bind, Law.ex_bind]
  refine Law.ex_congr _ fun J => ?_
  simp only [Law.ex_map, fill, Law.ex_sum, ex_coeff_restrict_sq]
  simp only [sum_filter (fun T => T ∩ J = _)]
  rw [sum_comm]
  simp

/-- A large set keeps more than `t` free variables with probability at least one half. -/
theorem half_le_pr_card_inter [DecidableEq ι] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {S : Finset ι} (large : 2 * (t + 1) ≤ p * S.card) :
    1 / 2 ≤ (randomSubset ι p).pr fun J => t < (S ∩ J).card := by
  have moment : ((randomSubset ι p).ex fun J => (1 / 2 : ℝ) ^ (S ∩ J).card) = (1 - p / 2) ^ S.card := by
    have (b : ι → Bool) : (1 / 2 : ℝ) ^ (S ∩ univ.filter fun i => b i).card = ∏ i ∈ S, if b i then 1 / 2 else 1 := by
      rw [← prod_filter, prod_const, inter_filter, inter_univ]
    simp only [randomSubset, Law.ex_map, this, Law.iid]
    rw [Law.ex_pi_prod_finset _ S fun _ (b : Bool) => if b then 1 / 2 else 1, prod_const, ex_coin h0 h1]
    exact congrArg (· ^ _) (by simp; ring)
  have decay : (1 - p / 2) ^ S.card ≤ (1 / 2) ^ (t + 1) :=
    calc _ ≤ Real.exp (-(p / 2)) ^ S.card := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(p / 2))]) _
      _ ≤ Real.exp (-1) ^ (t + 1) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
        push_cast
        linarith
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp 1])) _
  have cancel : (2 : ℝ) ^ t * (1 / 2) ^ t = 1 := by rw [← mul_pow]; norm_num
  have markov := (randomSubset ι p).pr_le_ex (E := fun J => ¬t < (S ∩ J).card) (φ := fun J => 2 ^ t * (1 / 2) ^ (S ∩ J).card)
    (fun _ => by positivity) fun J few => cancel.ge.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.1 few)) (by positivity))
  rw [Law.pr_not, Law.ex_const_mul, moment] at markov
  have := mul_le_mul_of_nonneg_left decay (by positivity : (0 : ℝ) ≤ 2 ^ t)
  rw [pow_succ, ← mul_assoc, cancel] at this
  linarith

variable {f : (ι → Bool) → Bool}

/-- **Linial, Mansour and Nisan.** A circuit of `s` AND and OR gates and depth `d + 1` has Fourier weight at most `s / 2 ^ t` on
the sets of size `4 (10 t) ^ (d + 1)` and more. Its output is written as a number in `[-1, 1]` by `φ`, such as `bitSign`. -/
theorem InSizeDepth.fourier_tail (hf : InSizeDepth .andOr f s (d + 1)) (pos : 1 ≤ t) {φ : Bool → ℝ} (hφ : ∀ b, |φ b| ≤ 1) :
    ∑ S : Finset ι with 4 * (10 * t) ^ (d + 1) ≤ S.card, coeff (fun x => φ (f x)) S ^ 2 ≤ s / 2 ^ t := by
  classical
  have ht : (1 : ℝ) ≤ t := by exact_mod_cast pos
  have one : (1 : ℝ) ≤ (10 * t) ^ d := one_le_pow₀ (by linarith)
  have collapse := MapInSizeDepth.switching hf pos
  have weight := ex_restricted_weight (fun x => φ (f x)) (1 / (10 * (10 * t) ^ d)) t
  rw [Law.pr_eq] at collapse
  have upper := (Law.ex_mono _ fun ρ => show ∑ S : Finset ι with t < S.card, coeff (fun x => φ (f (ρ.fill x))) S ^ 2 ≤ _ by
    split_ifs with deep
    · exact sum_coeff_sq_le_one (fun _ => hφ _) _
    · have low := ((not_not.1 fun h => deep ⟨(), h⟩).map φ).degreeLE
      exact (sum_eq_zero fun S hS => by rw [low S (mem_filter.1 hS).2]; simp).le).trans collapse
  rw [weight, pow_succ (2 : ℝ), ← div_div (s : ℝ), le_div_iff₀ two_pos, sum_mul] at upper
  rw [sum_filter]
  refine (sum_le_sum fun S _ => ?_).trans upper
  split_ifs with large
  · have large : 4 * (10 * t : ℝ) ^ (d + 1) ≤ S.card := by exact_mod_cast large
    have := half_le_pr_card_inter (p := 1 / (10 * (10 * t) ^ d)) (S := S) (t := t) (by positivity)
      ((div_le_one (by positivity)).2 (by linarith)) (by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        rw [pow_succ] at large
        generalize (10 * t : ℝ) ^ d = u at large one
        nlinarith)
    rw [mul_assoc]
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) (Law.pr_nonneg _ _)) two_pos.le

theorem bitSign_parityOf (x : ι → Bool) : bitSign (parityOf x) = chi univ x := by
  simp only [chi, bitSign_bool, ← prod_filter, prod_const, parityOf, decide_eq_true_eq]
  split_ifs with h
  exacts [h.neg_one_pow.symm, (Nat.not_odd_iff_even.1 h).neg_one_pow.symm]

/-- A small circuit of constant depth has little correlation with parity. -/
theorem InSizeDepth.parity_correlation (hf : InSizeDepth .andOr f s (d + 1)) (pos : 1 ≤ t)
    (large : 4 * (10 * t) ^ (d + 1) ≤ Fintype.card ι) :
    (2 * ((unif (ι → Bool)).pr fun x => f x = parityOf x) - 1) ^ 2 ≤ s / 2 ^ t := by
  rw [← Law.ex_bitSign_mul]
  simp only [bitSign_parityOf]
  exact (single_le_sum (f := fun S => coeff (fun x => bitSign (f x)) S ^ 2) (fun _ _ => sq_nonneg _)
    (mem_filter.2 ⟨mem_univ univ, large⟩)).trans (hf.fourier_tail pos fun b => (abs_bitSign b).le)

/-- **In depth `D`, the parity of `n` bits needs `2 ^ Ω(n ^ (1 / D))` AND and OR gates.** Håstad's sharper exponent `1 / (D - 1)`
is not proved here. -/
theorem InSizeDepth.parity_size (hf : InSizeDepth .andOr (parityOf (ι := ι)) s (d + 1)) (pos : 1 ≤ t)
    (large : 4 * (10 * t) ^ (d + 1) ≤ Fintype.card ι) : 2 ^ t ≤ s := by
  have := hf.parity_correlation pos large
  rw [Law.pr_eq_one _ fun _ => rfl, le_div_iff₀ (by positivity)] at this
  exact_mod_cast (by linarith : (2 : ℝ) ^ t ≤ s)

end Complexity
