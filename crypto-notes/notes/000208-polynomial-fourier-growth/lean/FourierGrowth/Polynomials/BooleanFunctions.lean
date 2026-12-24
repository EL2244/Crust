import FourierGrowth.NoisyNorm
import Shared.Algebra.MvPolynomial.Functions
/-!
# Boolean functions

The operations that preserve the degree, and the passage between the values 0, 1 and the values ±1.
-/
namespace FourierGrowth
open Finset Cube

variable {ι κ K : Type} [CommRing K] {f g : (ι → Bool) → Bool} {d : ℕ}

/-! ## Degrees -/

theorem HasDegree.rename (hf : HasDegree K f d) (e : ι → κ) : HasDegree K (fun x => f fun i => x (e i)) d :=
  HasDegreeLEIn.comp_affine hf fun i => hasCubeDegreeLE_bit (e i)

theorem HasDegree.restrict (hf : HasDegree K f d) (fixed : Complexity.Restriction ι) :
    HasDegree K (restrict f fixed) d :=
  HasDegreeLEIn.comp_affine hf fun i => hasCubeDegreeLE_comp_apply (fun b => if (fixed i).getD b then (1 : K) else 0) i

theorem HasDegree.xor (hf : HasDegree (ZMod 2) f d) (hg : HasDegree (ZMod 2) g d) :
    HasDegree (ZMod 2) (fun x => f x ^^ g x) d :=
  have sum : ∀ a b : Bool, ((if a then 1 else 0) + if b then 1 else 0 : ZMod 2) = if a ^^ b then 1 else 0 := by decide
  (HasDegreeLEIn.add hf hg).congr fun x => sum (f x) (g x)

theorem rho_pos (hd : 2 ≤ d) : 0 < rho d := by
  have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold rho
  positivity

theorem rho_le_one (hd : 2 ≤ d) : rho d ≤ 1 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_le_one_of_le₀ (by nlinarith) (by positivity)

theorem inv_rho (d : ℕ) : (rho d)⁻¹ = 11 * (d : ℝ) ^ 2 := by rw [rho, one_div, inv_inv]

/-! ## (-1)^f = 1 - 2f -/

variable (f)

theorem plusMinus_eq : plusMinus f = fun x => 1 - 2 * zeroOne f x := by
  funext x
  cases h : f x <;> norm_num [plusMinus, zeroOne, h]

theorem ex_zeroOne_nonneg (X : Law (ι → Bool)) : 0 ≤ X.ex (zeroOne f) :=
  X.ex_nonneg _ fun x => by unfold zeroOne; split_ifs <;> norm_num

variable [Fintype ι]

theorem levelL1_plusMinus {k : ℕ} (hk : 1 ≤ k) : levelL1 (plusMinus f) k = 2 * levelL1 (zeroOne f) k := by
  classical
  rw [levelL1, levelL1, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have nonempty : S ≠ ∅ := (card_pos.1 ((mem_powersetCard.1 hS).2 ▸ hk)).ne_empty
  simp [plusMinus_eq, coeff_sub, coeff_const, coeff_const_mul, nonempty, abs_mul]

theorem levelL1_plusMinus_zero : levelL1 (plusMinus f) 0 ≤ 1 := by
  simpa [levelL1] using (unif _).abs_ex_le_const (φ := plusMinus f) fun x => (abs_bitSign (f x)).le

theorem noisyNorm_plusMinus (ρ : ℝ) : noisyNorm ρ (plusMinus f) =
    |1 - 2 * (unif _).ex (zeroOne f)| + 2 * (noisyNorm ρ (zeroOne f) - (unif _).ex (zeroOne f)) := by
  rw [noisyNorm_eq_levels, noisyNorm_eq_levels, abs_of_nonneg (ex_zeroOne_nonneg f _), add_sub_cancel_left, mul_sum]
  congr 1
  · rw [plusMinus_eq, Law.ex_sub, Law.ex_const, Law.ex_const_mul]
  · exact sum_congr rfl fun k hk => by rw [levelL1_plusMinus f (mem_Icc.1 hk).1, mul_left_comm]

end FourierGrowth
