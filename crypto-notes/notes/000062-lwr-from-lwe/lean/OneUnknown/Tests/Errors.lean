import OneUnknown.ShortSecrets
import Shared.Probability.Concentration.Binomial
import Shared.Probability.Gaussian.Modular

/-! # Tests of the definitions of rounding and of the errors -/

namespace OneUnknown

/-- The example of Section 2: modulo 100, round to the nearest ten, with 5 going up. -/
theorem rounding_example :
    [43, 44, 45, 47, 76, 95].map (roundTo (q := 100) 10 50) = [4, 4, 5, 5, 8, 0] ∧
      roundingError 10 10 50 = interval 10 5 :=
  ⟨by decide, rfl⟩

theorem rounding_error_law : RoundingErrorLaw := by
  intro q k p _ _ _ o hq
  have error (x : ZMod q) : k * (roundTo p o x).val - x = errorOf k p o x := sub_eq_iff_eq_add'.2 (lift_roundTo hq o x)
  rw [funext error, ← Law.prod_map_snd (unif (ZMod p)) (roundingError k p o), ← law_roundTo_errorOf hq]
  rfl

/-- Modulo a prime power, a rounding error plus any other error is a unit as often as a uniform residue is. It differs
from a uniform residue by a multiple of `k`, and the prime divides `k`. -/
theorem nonUnit_convolution {q k p : ℕ} [NeZero q] [NeZero k] [NeZero p] (hq : q = k * p) (power : IsPrimePow q)
    (two : 2 ≤ k) (o : ℤ) (ψ : Law ℤ) : nonUnit (modulo q (convolution (roundingError k p o) ψ)) = ν q := by
  classical
  obtain ⟨ρ, j, prime, positive, power⟩ := (isPrimePow_nat_iff q).1 power
  have divides : (ρ : ℤ) ∣ k := by
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow prime).1 (Dvd.intro p (power.trans hq).symm)
    exact mod_cast dvd_pow_self ρ (by rintro rfl; simp at two)
  have same : ∀ y x : ZMod q, IsUnit (k * y - x) ↔ IsUnit x := ZMod.forall.2 fun y => ZMod.forall.2 fun x => by
    rw [show (k * y - x : ZMod q) = (k * y - x : ℤ) by simp, isUnit_intCast_iff prime positive power,
      isUnit_intCast_iff prime positive power, dvd_sub_right (divides.mul_right y)]
  let F (x : ZMod q) : ℝ := if ¬ IsUnit x then 1 else 0
  calc _ = 𝔼 e ← ψ, 𝔼 x ← modulo q (roundingError k p o), F (x + e) := by
        rw [nonUnit, Law.pr_eq, Law.ex_comm]
        simp [modulo, convolution, F]
    _ = 𝔼 e ← ψ, 𝔼 x : ZMod q, F (x + -e) := Law.ex_congr _ fun e => by
        rw [← rounding_error_law q k p o hq, Law.ex_map]
        exact Law.ex_congr (unif _) fun x => by simp only [F, sub_add, same, ← sub_eq_add_neg]
    _ = ν q := by simp only [ex_add_right, Law.ex_const]; exact (Law.pr_eq _ _).symm

theorem errors_are_often_units : ErrorsAreOftenUnits := by
  intro q k p _ _ _ o ψ hq power two
  have half (ψ) := (nonUnit_convolution hq power two o ψ).trans_le (ν_le_half power)
  exact ⟨by simpa only [convolution_zero] using half (.pure 0), half ψ⟩

theorem medianZero_of_symmetric {ψ : Law ℤ} (symmetric : ∀ F : ℤ → ℝ, 𝔼 e ← ψ, F (-e) = ψ.ex F) : MedianZero ψ := by
  have same : ψ.pr (· ≤ 0) = ψ.pr (0 ≤ ·) := by
    simpa only [Law.pr_eq, neg_nonneg] using symmetric fun e => if 0 ≤ e then 1 else 0
  have cover := (ψ.pr_true).ge.trans (ψ.pr_le_add fun e _ => le_total 0 e)
  constructor <;> linarith

/-- The law `Bin₂` of the examples in Section 6. -/
theorem binomial_example :
    [-2, -1, 0, 1, 2].map (centeredBinomial 2).mass = [1 / 16, 4 / 16, 6 / 16, 4 / 16, 1 / 16] := by
  have mass (x : ℤ) : (centeredBinomial 2).mass x =
      𝔼 heads ← binomial 4 (1 / 2), if (heads : ℤ) - (2 : ℕ) = x then 1 else 0 := Law.pr_eq _ _
  simp only [List.map, mass, ex_binomial (p := 1 / 2) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, Nat.choose]

theorem narrow_binomial (η : ℕ) : Narrow η (centeredBinomial η) := by
  intro e mem
  obtain ⟨heads, possible, rfl⟩ := Law.mem_support_map.1 mem
  have := le_of_mem_support_binomial possible
  exact abs_le.2 (by omega)

theorem medianZero_binomial (η : ℕ) : MedianZero (centeredBinomial η) := by
  refine medianZero_of_symmetric fun F => ?_
  show 𝔼 heads ← binomial _ _, F (-(heads - η)) = 𝔼 heads ← binomial _ _, F (heads - η)
  rw [ex_binomial (by norm_num) (by norm_num), ex_binomial (by norm_num) (by norm_num), ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j mem => ?_
  have le := Finset.mem_range_succ_iff.1 mem
  rw [Nat.add_sub_cancel, Nat.choose_symm le, Nat.sub_sub_self le, show -(((2 * η - j : ℕ) : ℤ) - η) = j - η by omega,
    sub_half, mul_comm ((1 / 2 : ℝ) ^ j)]

theorem narrow_gaussian (σ : ℝ) (η : ℕ) : Narrow η (truncatedGaussian σ η) := by
  intro e mem
  refine abs_le.2 (Finset.mem_Icc.1 (by_contra fun outside => ?_))
  refine Law.mem_support.1 mem ?_
  rw [Law.mass, Law.pr_eq, ex_truncatedGaussian]
  simp only [mul_boole, Finset.sum_ite_eq', ite_eq_right outside, zero_div]

theorem medianZero_gaussian (σ : ℝ) (η : ℕ) : MedianZero (truncatedGaussian σ η) := by
  refine medianZero_of_symmetric fun F => ?_
  rw [ex_truncatedGaussian, ex_truncatedGaussian]
  congr 1
  refine Finset.sum_equiv (Equiv.neg ℤ) (fun e => ?_) fun e _ => ?_
  · simp only [Finset.mem_Icc, Equiv.neg_apply]
    omega
  · simp [gaussianWeight]

theorem standard_errors : StandardErrors := fun η σ => by
  simp [narrow_binomial, medianZero_binomial, narrow_gaussian, medianZero_gaussian]

end OneUnknown
