import HypercubeSlicing.Statements
import HypercubeSlicing.Slicing.Exponents
import HypercubeSlicing.Background.Pairing
import Shared.LinearAlgebra.Logb

/-!
# The two properties force the logarithm (Section 5)

A positive vector whose `g`th exponent is at most `j` can be lowered to a vector whose only zero is in position `g`, at a
cost of a factor at most `2 * 2 ^ j - 2` in probability. Vectors with a zero are rare. Hence few of the exponents are at most `log m`.
-/

namespace HypercubeSlicing

open Finset

variable {m : ℕ} {ν : Law (Fin m → ℕ)}

/-- The set `Z_g` of vectors whose only zero is in position `g`. -/
def OnlyZeroAt (g : Fin m) (k : Fin m → ℕ) : Prop := ∀ h, k h = 0 ↔ h = g

/-- The sets `Z_g` are disjoint, and contain no positive vector. -/
theorem sum_pr_onlyZeroAt_le (hν : Admissible ν) : ∑ g, ν.pr (OnlyZeroAt g) ≤ 1 / 64 := by
  classical
  have : ∑ g, ν.pr (OnlyZeroAt g) ≤ ν.pr (¬AllPositive ·) := by
    rw [← Law.ex_card_filter, Law.pr_eq]
    refine ν.ex_mono fun k => ?_
    by_cases hk : AllPositive k
    · have none (g : Fin m) : ¬OnlyZeroAt g k := fun h => (hk g).ne' ((h g).2 rfl)
      simp [hk, none]
    · rw [ite_eq_left hk, Nat.cast_le_one, card_le_one]
      exact fun g hg h hh => ((mem_filter.1 hh).2 g).1 (((mem_filter.1 hg).2 g).2 rfl)
  linarith [ν.pr_not AllPositive, hν.positive]

/-- Lower the `g`th exponent to 0 in steps of one unit. The factor is `2 + 4 + … + 2 ^ j`. -/
theorem pr_small_exponent_le (hν : Admissible ν) (g : Fin m) (j : ℕ) :
    ν.pr (fun k => AllPositive k ∧ k g ≤ j) ≤ (2 * 2 ^ j - 2) * ν.pr (OnlyZeroAt g) := by
  induction j with
  | zero => rw [ν.pr_eq_zero fun k h => (h.1 g).not_ge h.2]; simp
  | succ j ih =>
    calc _ ≤ 2 * ν.pr fun k => OnlyZeroAt g k ∨ AllPositive k ∧ k g ≤ j := by
          refine pr_le_of_partners ν zero_le_two (fun k b => k - e g = b) (fun k ⟨hk, small⟩ => ?_)
            fun k l _ hk hl h h' => eq_of_sub_e_eq hk.1 hl.1 (h.trans h'.symm)
          refine ⟨_, rfl, ?_, hν.mass_le k hk g⟩
          by_cases last : k g = 1
          · exact .inl fun h => by have := hk h; grind [sub_e_apply]
          · exact .inr ⟨fun h => by have := hk h; grind [sub_e_apply], by grind [sub_e_apply]⟩
      _ ≤ _ := by rw [pow_succ]; linarith [ν.pr_or_le (OnlyZeroAt g) fun k => AllPositive k ∧ k g ≤ j]

open Classical in
/-- Given that all exponents are positive, the expected number of them that are at most `j` is at most
`2 ^ (j + 1) / 63`. -/
theorem ex_card_small_exponents_le (hν : Admissible ν) (j : ℕ) :
    (ν.cond AllPositive).ex (fun k => #{g | k g ≤ j}) ≤ 2 ^ (j + 1) / 63 := by
  have likely : 0 < ν.pr AllPositive := hν.positive.trans_lt' (by norm_num)
  have total : ∑ g, ν.pr (fun k => AllPositive k ∧ k g ≤ j) ≤ 2 * 2 ^ j * ∑ g, ν.pr (OnlyZeroAt g) := by
    rw [mul_sum]
    exact sum_le_sum fun g _ => by linarith [pr_small_exponent_le hν g j, ν.pr_nonneg (OnlyZeroAt g)]
  have power : (0 : ℝ) ≤ 2 ^ j := by positivity
  rw [Law.ex_card_filter (E := fun g (k : Fin m → ℕ) => k g ≤ j)]
  simp only [Law.pr_cond likely]
  rw [← sum_div, div_le_iff₀ likely, pow_succ]
  linarith [mul_le_mul_of_nonneg_left (sum_pr_onlyZeroAt_le hν) power, mul_le_mul_of_nonneg_left hν.positive power]

/-- If `2 ^ j ≤ m`, then on average nearly all the exponents exceed `j`. -/
theorem le_sum_pr_large_exponent (hν : Admissible ν) {j : ℕ} (hj : (2 : ℝ) ^ j ≤ m) :
    61 / 64 * (m : ℝ) ≤ ∑ g, ν.pr fun k => j < k g := by
  have each (g : Fin m) : 63 / 64 - 2 * m * ν.pr (OnlyZeroAt g) ≤ ν.pr fun k => j < k g := by
    have split : ν.pr AllPositive ≤ ν.pr (fun k => AllPositive k ∧ k g ≤ j) + ν.pr fun k => j < k g :=
      ν.pr_le_add fun k hk => (le_or_gt (k g) j).imp_left (⟨hk, ·⟩)
    have nonneg := ν.pr_nonneg (OnlyZeroAt g)
    linarith [hν.positive, pr_small_exponent_le hν g j, mul_le_mul_of_nonneg_right hj nonneg]
  have total := sum_le_sum (s := univ) fun g _ => each g
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  linarith [mul_le_mul_of_nonneg_left (sum_pr_onlyZeroAt_le hν) m.cast_nonneg]

theorem admissible_exponents_are_large : AdmissibleExponentsAreLarge := by
  intro m ν hν
  obtain rfl | pos := m.eq_zero_or_pos
  · simp [expectedDegree]
  have most := le_sum_pr_large_exponent hν (j := Nat.log 2 m) (mod_cast Nat.pow_log_le_self 2 pos.ne')
  have markov (g : Fin m) : ν.pr (fun k => Nat.log 2 m < k g) * Real.logb 2 m ≤ ν.ex fun k => k g := by
    rw [Law.pr_eq, ← Law.ex_mul_const]
    refine ν.ex_mono fun k => ?_
    split_ifs with large
    · rw [one_mul]
      exact (Real.logb_lt_natLog_two_add_one m).le.trans (mod_cast large)
    · simp
  calc _ ≤ (∑ g, ν.pr fun k => Nat.log 2 m < k g) * Real.logb 2 m :=
        mul_le_mul_of_nonneg_right most (Real.logb_two_natCast_nonneg m)
    _ ≤ expectedDegree ν := by rw [sum_mul, expectedDegree, Law.ex_sum]; exact sum_le_sum fun g _ => markov g

end HypercubeSlicing
