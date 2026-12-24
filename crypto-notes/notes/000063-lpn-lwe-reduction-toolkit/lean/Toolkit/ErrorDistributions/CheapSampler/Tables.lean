import Toolkit.Background
import Toolkit.Statements.ErrorDistributions
import Shared.Probability.Concentration.Binomial
import Shared.Probability.Gaussian.Modular
/-! The probabilities of the Gaussian and binomial errors as rational numbers, which Lean's kernel can compute with. -/
namespace Toolkit
noncomputable section
open Law Finset

/-! ## The Gaussian of the numerical cases -/

theorem gaussianWidth_pos : 0 < gaussianWidth := by
  have : 0 < Real.log (21 / 20) := Real.log_pos (by norm_num)
  unfold gaussianWidth; positivity

/-- Its weights are the paper's. -/
theorem gaussianWeight_gaussianWidth (x : ℤ) : gaussianWeight gaussianWidth x = (20 / 21) ^ x.natAbs ^ 2 := by
  have : 0 < Real.log (21 / 20) := Real.log_pos (by norm_num)
  have ratio : (20 / 21 : ℝ) = Real.exp (-Real.log (21 / 20)) := by rw [Real.exp_neg, Real.exp_log] <;> norm_num
  rw [gaussianWeight, gaussianWidth, Real.sq_sqrt (by positivity), ratio, ← Real.exp_nat_mul, Nat.cast_pow, Nat.cast_natAbs,
    Int.cast_abs, sq_abs]
  congr 1; field_simp

theorem mass_gaussian (b : ℕ) (x : ℤ) : (gaussian b).mass x =
    if |x| ≤ b then (20 / 21) ^ x.natAbs ^ 2 / ∑ k ∈ Icc (-b : ℤ) b, (20 / 21 : ℝ) ^ k.natAbs ^ 2 else 0 := by
  rw [gaussian, mass_def, pr_eq, ex_truncatedGaussian]
  simp only [gaussianWeight_gaussianWidth, mul_boole, sum_ite_eq', ite_div, zero_div, mem_Icc, abs_le]

theorem mass_wholeGaussian {q : ℕ} [NeZero q] (a : ZMod q) : (discreteGaussianMod q gaussianWidth).mass a =
    ∑' x : ℤ, if (x : ZMod q) = a then (20 / 21) ^ x.natAbs ^ 2 / ∑' k : ℤ, (20 / 21 : ℝ) ^ k.natAbs ^ 2 else 0 := by
  simp only [mass_discreteGaussianMod (NeZero.pos q) gaussianWidth_pos, discreteGaussianMass, gaussianWeight_gaussianWidth]

/-- No bounded test tells the Gaussian on all the integers from the one on `[-46, 46]` by more than `2 ^ -44`. This crude
bound is enough for the difference to fit into the remainder `β` of Theorem 6.5. -/
theorem wholeGaussian_close {q : ℕ} [NeZero q] {F : ZMod q → ℝ} (bounded : ∀ a, |F a| ≤ 1) :
    |(discreteGaussianMod q gaussianWidth).ex F - (gaussian 46).ex fun x => F x| ≤ 2⁻¹ ^ 44 := by
  have tail : gaussianWeight gaussianWidth ((46 : ℕ) + 1) ≤ 2⁻¹ ^ 47 := by
    rw [show ((46 : ℕ) + 1 : ℝ) = ((47 : ℕ) : ℤ) by norm_num, gaussianWeight_gaussianWidth, Int.natAbs_natCast, sq, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  refine ((close_truncatedGaussian (NeZero.pos q) gaussianWidth_pos 46).abs_ex_sub_le_mul
    (fun a => (abs_le.1 (bounded a)).1) fun a => (abs_le.1 (bounded a)).2).trans ?_
  linarith

/-! ## Tables of probabilities -/

namespace CheapSampler

/-- `p` lists the probabilities of `ψ`, which lives on `[-46, 46]`. -/
structure Tabulates (p : ℤ → ℚ) (ψ : Law ℤ) : Prop where
  mass : ∀ x, ψ.mass x = p x
  support : ∀ x, 46 < |x| → p x = 0

/-- A mean under `ψ`, shifted by at most one, is a sum over `[-47, 47]`. -/
theorem Tabulates.ex_shift {p : ℤ → ℚ} {ψ : Law ℤ} (table : Tabulates p ψ) (t : ℤ) (small : t.natAbs ≤ 1) (F : ℤ → ℝ) :
    (ψ.ex fun x => F (x + t)) = ∑ x ∈ Icc (-47) 47, p (x - t) * F x := by
  have inside : ψ.support ⊆ (Icc (-47) 47).map (Equiv.subRight t).toEmbedding := fun x drawn => by
    have near : |x| ≤ 46 := not_lt.1 fun far => mem_support.1 drawn (by rw [table.mass, table.support x far, Rat.cast_zero])
    rw [abs_le] at near
    rw [mem_map_equiv, Equiv.subRight_symm_apply, mem_Icc]; omega
  rw [ψ.ex_eq_sum_of_subset inside, sum_map]
  simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply, table.mass, sub_add_cancel]

/-- The mean of a rational function is a rational number. -/
theorem Tabulates.ex_eq {p : ℤ → ℚ} {ψ : Law ℤ} (table : Tabulates p ψ) (F : ℤ → ℚ) :
    (ψ.ex fun x => F x) = (∑ x ∈ Icc (-47) 47, p x * F x : ℚ) := by
  simpa using table.ex_shift 0 (by decide) fun x => F x

def gaussianTable (b : ℕ) (x : ℤ) : ℚ :=
  if |x| ≤ b then (20 / 21) ^ x.natAbs ^ 2 / ∑ k ∈ Icc (-b : ℤ) b, (20 / 21) ^ k.natAbs ^ 2 else 0

theorem gaussian_tabulates (b : ℕ) (narrow : b ≤ 46) : Tabulates (gaussianTable b) (gaussian b) where
  mass x := by rw [mass_gaussian, gaussianTable]; split <;> push_cast <;> rfl
  support x far := ite_eq_right (by omega)

/-- The binomial coefficient is written with factorials, which the kernel evaluates quickly. -/
def binomialTable (η : ℕ) (x : ℤ) : ℚ :=
  if |x| ≤ η then ((2 * η).descFactorial (x + η).toNat / (x + η).toNat.factorial : ℕ) * (1 / 2) ^ (2 * η) else 0

theorem binomial_tabulates (η : ℕ) (narrow : η ≤ 46) : Tabulates (binomialTable η) (Bin η) where
  mass x := by
    rw [binomialTable, ← Nat.choose_eq_descFactorial_div_factorial]
    split_ifs with inside
    · rw [abs_le] at inside
      have weight : (Bin η).mass x = (law (hammingNorm : (Fin (2 * η) → ZMod 2) → ℕ)).mass (x + η).toNat := by
        rw [Bin, law, mass_map, mass_map]
        exact pr_congr _ fun v => by omega
      rw [weight, law_hammingNorm, mass_binomial (by norm_num) (by norm_num), Fintype.card_fin, sub_half, ← pow_add,
        Nat.add_sub_cancel' (by omega)]
      push_cast; rfl
    · rw [Rat.cast_zero]
      exact mass_eq_zero (mt Bin_abs inside)
  support x far := ite_eq_right (by omega)

end CheapSampler
end
end Toolkit
