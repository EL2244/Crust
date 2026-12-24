import Shared.Complexity.Math.Sizes
import Shared.Cryptography.Indist
import Shared.Cryptography.OneWay.Counting
import Shared.Probability.Concentration.Hoeffding

/-! # Two facts about distinguishers -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Finset

variable {X : Type} [Bits X] {μ ν : Law X} {Z : ℕ} {ε : ℝ}

/-- An event that a small circuit can test has about the same probability under indistinguishable distributions. -/
theorem pr_le_of_test (h : μ ≈[Z, ε] ν) {E : X → Prop} {_ : DecidablePred E}
    (size : HasCirc (fun x => if E x then (1 : F2) else 0) Z) : μ.pr E ≤ ν.pr E + ε := by
  have advantage := (abs_le.1 (h _ size)).2
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] at advantage
  linarith

/-- If 16Z² samples tell μ from ν with advantage at most 1/2, then a single sample gives an advantage of at most 1/Z.
Otherwise the fraction of accepting runs would tell the two cases apart, by Hoeffding's inequality. -/
theorem indist_of_many_samples (two_le : 2 ≤ Z)
    (h : μ.iid (Fin (16 * Z ^ 2)) ≈[Z ^ 25, 1 / 2] ν.iid (Fin (16 * Z ^ 2))) : μ ≈[Z, 1 / Z] ν := by
  intro D size
  by_contra! far
  let count (x : Fin (16 * Z ^ 2) → X) : ℕ := #{i | D (x i) = 1}
  let Typical (μ : Law X) (c : ℕ) : Prop := |c / (16 * Z ^ 2 : ℕ) - μ.pr (D · = 1)| < 1 / (2 * Z)
  -- The number of accepting runs is usually typical of the true distribution,
  have hoeffding (μ : Law X) : ((μ.iid _).pr fun x => ¬Typical μ (count x)) ≤ 2 / 9 := by
    have tail := μ.hoeffding_frequency (Fin (16 * Z ^ 2)) (D · = 1) (ε := 1 / (2 * Z)) (by positivity)
    have exponent : 2 * (16 * Z ^ 2 : ℕ) * (1 / (2 * Z)) ^ 2 = (8 : ℝ) := by push_cast; field_simp; norm_num
    have small : (Real.exp 8)⁻¹ ≤ 9⁻¹ := inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 8])
    rw [Fintype.card_fin, exponent, Real.exp_neg] at tail
    exact (Law.pr_mono _ fun x => not_lt.1).trans (tail.trans (by linarith))
  -- it is never typical of both,
  have not_both (c : ℕ) (near : Typical μ c) : ¬Typical ν c := fun near' => far.not_gt <|
    calc _ < 1 / (2 * Z) + (1 / (2 * Z) : ℝ) :=
          (abs_sub_le ..).trans_lt (add_lt_add ((abs_sub_comm ..).trans_lt near) near')
      _ = _ := by ring
  -- and a small circuit can count.
  have test : HasCirc (fun x => if Typical μ (count x) then (1 : F2) else 0) (Z ^ 25) :=
    (hasCirc_count (fun i : Fin (16 * Z ^ 2) => size.comp_proj (.apply i)) (Fintype.card_fin _).le
      fun c => if Typical μ c then 1 else 0).mono (by monomial_bound two_le)
  have usually := hoeffding μ
  rw [Law.pr_not] at usually
  linarith [pr_le_of_test h test, (ν.iid _).pr_mono fun x => not_both (count x), hoeffding ν]

end OwnKey
