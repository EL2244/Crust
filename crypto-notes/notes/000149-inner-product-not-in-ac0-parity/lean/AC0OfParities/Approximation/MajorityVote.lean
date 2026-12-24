import AC0OfParities.Basic
import Shared.Probability.Concentration.Hoeffding

/-!
# Reducing the error by a majority vote

Take `t` independent copies of a probabilistic polynomial, and feed them to the multilinear polynomial for majority. A copy that
errs may return any integer. This does no harm: once most of the variables are set to the same bit, the multilinear polynomial is
constant in the others.
-/

namespace AC0OfParities

open Finset

variable {Ω : Type} {A : Set (Ω → ZMod 2)} {f : Ω → ZMod 2} {t w : ℕ}

/-- Whether more than half of the bits are 1. -/
def majority (x : Fin t → ZMod 2) : ZMod 2 := if t < 2 * #{i | x i = 1} then 1 else 0

theorem majority_eq {x : Fin t → ZMod 2} {b : ZMod 2} (few : 2 * #{i | x i ≠ b} < t) : majority x = b := by
  obtain rfl | rfl := bit_cases b
  · simp only [(by decide : ∀ c : ZMod 2, c ≠ 0 ↔ c = 1)] at few
    exact ite_eq_right (by omega)
  · have : #{i | x i = 1} + #{i | x i ≠ 1} = t := by rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
    exact ite_eq_left (by omega)

/-- The multilinear polynomial that equals majority on `{0, 1} ^ t`. -/
def majorityPolynomial (v : Fin t → ℤ) : ℤ :=
  ∑ x : Fin t → ZMod 2, (majority x).val * ∏ i, if x i = 1 then v i else 1 - v i

theorem isPolynomialIn_majorityPolynomial {P : Fin t → Ω → ℤ} (hP : ∀ i, IsPolynomialIn A (P i) w) :
    IsPolynomialIn A (fun z => majorityPolynomial (P · z)) (t * w) := by
  refine .sum fun x _ => .const_mul _ (.mono (.prod (d := fun _ => w) fun i _ => ?_) (by simp))
  split_ifs
  exacts [hP i, .sub (.const 1) (hP i)]

/-- If most of the variables equal the bit `b`, the value is `b`, whatever integers the others are. -/
theorem majorityPolynomial_eq {v : Fin t → ℤ} {b : ZMod 2} (few : 2 * #{i | v i ≠ b.val} < t) : majorityPolynomial v = b.val := by
  have total : ∑ x : Fin t → ZMod 2, (∏ i, if x i = 1 then v i else 1 - v i) = 1 := by
    rw [← Fintype.prod_sum fun i (c : ZMod 2) => if c = 1 then v i else 1 - v i]
    exact prod_eq_one fun i _ => by simp [Complexity.F2.sum_univ]
  have vote (x : Fin t → ZMod 2) (nonzero : (∏ i, if x i = 1 then v i else 1 - v i) ≠ 0) : majority x = b := by
    refine majority_eq (few.trans_le' (Nat.mul_le_mul_left 2 (card_le_card fun i => ?_)))
    simp only [mem_filter, mem_univ, true_and]
    refine fun differs agrees => nonzero (prod_eq_zero (mem_univ i) ?_)
    rw [agrees]
    exact (by decide : ∀ c b : ZMod 2, c ≠ b → (if c = 1 then (b.val : ℤ) else 1 - b.val) = 0) _ _ differs
  rw [majorityPolynomial, ← mul_one (b.val : ℤ)]
  conv_rhs => rw [← total, mul_sum]
  exact sum_congr rfl fun x _ => mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun nonzero => by rw [vote x nonzero])

/-- By Hoeffding's inequality, a vote among `t` copies reduces the error from 1/4 to `exp (-t / 8)`. -/
theorem HasProbabilisticPolynomial.majority_vote (hf : HasProbabilisticPolynomial A f w (1 / 4)) (t : ℕ) :
    HasProbabilisticPolynomial A f (t * w) (Real.exp (-t / 8)) := by
  obtain ⟨μ, degree, error⟩ := hf
  refine ⟨(μ.iid (Fin t)).map fun P z => majorityPolynomial (P · z), fun Q hQ => ?_, fun z => ?_⟩
  · obtain ⟨P, hP, rfl⟩ := Law.mem_support_map.1 hQ
    exact isPolynomialIn_majorityPolynomial fun i => degree _ (Law.mem_support_pi.1 hP i)
  · have hoeffding := Law.hoeffding_count_upper (μ := fun _ : Fin t => μ) (S := univ) (E := fun _ P => P z ≠ (f z).val)
      (ε := 1 / 4) (fun _ _ => error z) (by norm_num)
    rw [card_univ, Fintype.card_fin] at hoeffding
    refine ((μ.iid (Fin t)).pr_mono fun P wrong => ?_).trans (hoeffding.trans_eq (congrArg _ (by ring)))
    have many : (t : ℝ) ≤ 2 * #{i | P i z ≠ (f z).val} := by exact_mod_cast not_lt.1 (mt majorityPolynomial_eq wrong)
    linarith

end AC0OfParities
