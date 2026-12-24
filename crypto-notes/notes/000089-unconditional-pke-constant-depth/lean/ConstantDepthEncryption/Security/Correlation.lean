import ModThree.Blocks.OddPrimes
import Shared.Algebra.MvPolynomial.Functions
import Shared.Complexity.Definitions.ProbPolynomial
import Shared.Probability.Fourier.ComplexMean

/-!
# A polynomial modulo `p` cannot count modulo `q` (Theorem 7.3)

This is Theorem 5.2 of the companion note, whose proof we import from the project `mod-three-correlation-bound`.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Finset

/-- The modulus `q` that is hard for Eve when her gates count modulo `p`. -/
def hardModulus (p : ℕ) : ℕ := if p = 2 then 3 else 2

theorem hardModulus_eq (p : ℕ) : hardModulus p = 2 ∨ hardModulus p = 3 := by unfold hardModulus; split_ifs <;> simp

/-- `e(|v| / q) = exp (2πi |v| / q)`, where `|v|` is the number of ones in `v`. -/
def wave {ι : Type} [Fintype ι] (q : ℕ) (v : ι → Bool) : ℂ := Real.fourierChar (#{i | v i} / q : ℝ)

/-- The bound `ε(k, D)` of Theorem 7.3. The inner quotient is rounded down. -/
def correlationBound (p k D : ℕ) : ℝ := p * Real.exp (-(k / (101 * (D + 1) ^ 2) : ℕ) / p ^ 2)

/-- **Theorem 7.3**, for polynomials with the values 0 and 1. -/
theorem correlation_bound {p D : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {f : (ι → Bool) → Bool} (degree : DegreeModLE p f D) :
    ‖(unif (ι → Bool)).cex fun v => wave (hardModulus p) v * (if f v then 1 else 0)‖ ≤
      p * correlationBound p (Fintype.card ι) D / 2 := by
  -- The companion note numbers the bits.
  let number := Fintype.equivFin ι
  have renumbered : DegreeModLE p (fun x => f (x ∘ number)) (D * 1) :=
    degree.comp fun i => hasCubeDegreeLE_comp_apply (fun b => if b then 1 else 0) (number i)
  have bound := (ModThree.correlation_modulo_prime p (Fintype.card ι) D).2 _ (mul_one D ▸ renumbered)
  have uniform : (law fun x : _ → Bool => x ∘ number) = unif (ι → Bool) :=
    law_bijective (number.symm.arrowCongr (.refl _)).bijective
  have same_wave (x : Fin (Fintype.card ι) → Bool) :
      wave (hardModulus p) (x ∘ number) = ModThree.e (ModThree.weight x / if p = 2 then 3 else 2) := by
    have ones : #{i | (x ∘ number) i} = #{i | x i} := card_equiv number (by simp)
    rw [wave, ones, ModThree.e, ModThree.weight_eq_card, hardModulus, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [← uniform, law, Law.cex_map, cex_unif, ← Fintype.expect_eq_sum_div_card]
  simp only [same_wave]
  exact bound

end ConstantDepthEncryption
