import FourierGrowth.Polynomials
import FourierGrowth.Polynomials.Products
import Shared.LinearAlgebra.Sums
/-!
# The Boolean radius

What is the least amount of noise that works? Theorem 1.1 bounds the radius from below, and the AND of d bits bounds it
from above. That the upper bound has the right order is equivalent to the conjecture L_{1,k} ≤ O(d)^k.
-/
noncomputable section
namespace FourierGrowth
open Finset Cube

variable {d : ℕ} {ρ : ℝ}

/-! ## The AND of d bits -/

/-- The AND of `d` bits. -/
def andOfAll (d : ℕ) (x : Fin d → Bool) : Bool := ∀ i, x i

theorem hasDegree_andOfAll (K : Type) [CommRing K] (d : ℕ) : HasDegree K (andOfAll d) d :=
  ((HasDegreeLEIn.prod_coord univ).mono (by simp)).congr fun x => by simp [cubePoint, andOfAll, prod_boole]

theorem coeff_andOfAll (S : Finset (Fin d)) : coeff (zeroOne (andOfAll d)) S = 1 / 2 ^ d * (-1) ^ S.card := by
  have factor (b : Bool) : 1 + -1 * bitSign b = 2 * if b then 1 else 0 := by cases b <;> norm_num
  have expansion : zeroOne (andOfAll d) = fun x => 1 / 2 ^ d * ∑ S : Finset (Fin d), (∏ _i ∈ S, -1) * chi S x := by
    funext x
    simp only [sum_prod_mul_chi, factor, prod_mul_distrib, prod_boole]
    simp [zeroOne, andOfAll]
  rw [expansion, coeff_const_mul, coeff_sum_mul_chi, prod_const]

/-- The AND of d bits has norm 1 + 2^(1-d) ((1 + ρ)^d - 2). -/
theorem noisyNorm_andOfAll (hd : 1 ≤ d) (ρ : ℝ) :
    noisyNorm ρ (plusMinus (andOfAll d)) = 1 + 2 / 2 ^ d * ((1 + ρ) ^ d - 2) := by
  have mean : (unif _).ex (zeroOne (andOfAll d)) = 1 / 2 ^ d := by simpa using coeff_andOfAll (d := d) ∅
  have binomial : ∑ S : Finset (Fin d), ρ ^ S.card = (1 + ρ) ^ d := by
    simpa [add_comm] using Fin.sum_pow_mul_eq_add_pow (n := d) ρ 1
  have norm : noisyNorm ρ (zeroOne (andOfAll d)) = (1 + ρ) ^ d * (1 / 2 ^ d) := by
    simp [noisyNorm, coeff_andOfAll, abs_mul, abs_inv, ← sum_mul, binomial]
  have rare : 2 * (1 / 2 ^ d) ≤ (1 : ℝ) := by
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_self_pow₀ one_le_two (by omega)
  rw [noisyNorm_plusMinus, mean, norm, abs_of_nonneg (sub_nonneg.2 rare)]
  ring

/-! ## The values of ρ that work -/

/-- The set whose supremum is the Boolean radius. -/
def workingRates (d : ℕ) : Set ℝ :=
  {ρ | 0 ≤ ρ ∧ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), HasDegree (ZMod 2) f d → noisyNorm ρ (plusMinus f) ≤ 1}

theorem rho_mem_workingRates (hd : 2 ≤ d) : rho d ∈ workingRates d :=
  ⟨(rho_pos hd).le, fun _ _ hf => hf.noisyNorm_le_one hd⟩

theorem le_of_mem_workingRates (hd : 2 ≤ d) (h : ρ ∈ workingRates d) : ρ ≤ (2 : ℝ) ^ (1 / (d : ℝ)) - 1 := by
  have norm := h.2 d _ (hasDegree_andOfAll _ d)
  rw [noisyNorm_andOfAll (by omega), add_le_iff_nonpos_right] at norm
  have power : (1 + ρ) ^ d ≤ 2 := sub_nonpos.1 (nonpos_of_mul_nonpos_right norm (by positivity))
  have base : 0 ≤ 1 + ρ := by linarith [h.1]
  rw [le_sub_iff_add_le', one_div, ← Real.pow_rpow_inv_natCast base (show d ≠ 0 by omega)]
  exact Real.rpow_le_rpow (pow_nonneg base d) power (by positivity)

theorem le_booleanRadius (hd : 2 ≤ d) (h : ρ ∈ workingRates d) : ρ ≤ booleanRadius d :=
  le_csSup ⟨_, fun _ => le_of_mem_workingRates hd⟩ h

/-- **1/(11d²) ≤ ρ*_d ≤ 2^(1/d) - 1.** -/
theorem radius_bounds : RadiusBounds := fun _ hd =>
  ⟨le_booleanRadius hd (rho_mem_workingRates hd),
    csSup_le ⟨_, rho_mem_workingRates hd⟩ fun _ => le_of_mem_workingRates hd⟩

/-- The supremum is attained: the Boolean radius is the largest ρ that works. -/
theorem booleanRadius_works (hd : 2 ≤ d) {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : HasDegree (ZMod 2) f d) :
    noisyNorm (booleanRadius d) (plusMinus f) ≤ 1 := by
  have continuous : Continuous fun ρ => noisyNorm ρ (plusMinus f) := by unfold noisyNorm; fun_prop
  exact closure_minimal (fun _ works => works.2 n f hf) (isClosed_le continuous continuous_const)
    (csSup_mem_closure ⟨_, rho_mem_workingRates hd⟩ ⟨_, fun _ => le_of_mem_workingRates hd⟩)

/-! ## The conjecture -/

/-- Fourier growth with base `b` makes the norm at most 2 at ρ = 1/(2b). -/
theorem noisyNorm_le_two {n : ℕ} {F : (Fin n → Bool) → ℝ} {b : ℝ} (hb : 0 < b) (growth : ∀ k, levelL1 F k ≤ b ^ k) :
    noisyNorm (1 / 2 / b) F ≤ 2 := by
  have mean : |(unif _).ex F| ≤ 1 := by simpa [levelL1] using growth 0
  have level (k : ℕ) : (1 / 2 / b) ^ k * levelL1 F k ≤ (1 / 2) ^ k :=
    (mul_le_mul_of_nonneg_left (growth k) (by positivity)).trans_eq (by rw [← mul_pow, div_mul_cancel₀ _ hb.ne'])
  have levels := (sum_le_sum fun k (_ : k ∈ Icc 1 n) => level k).trans
    (Real.sum_pow_le_two_mul_pow (by norm_num) le_rfl fun k hk => (mem_Icc.1 hk).1)
  rw [noisyNorm_eq_levels, Fintype.card_fin]
  linarith

/-- Adding polynomials in disjoint variables multiplies their norms, so a bounded norm is at most 1. -/
theorem mem_workingRates_of_bounded {B : ℝ} (hρ : 0 ≤ ρ)
    (bounded : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), HasDegree (ZMod 2) f d → noisyNorm ρ (plusMinus f) ≤ B) :
    ρ ∈ workingRates d := by
  refine ⟨hρ, fun n f hf => ?_⟩
  rw [← complexNorm_ofReal]
  refine complexNorm_le_one_of_bounded (fun g => ∃ f, HasDegree (ZMod 2) f d ∧ g = fun x => (plusMinus f x : ℂ)) B
    ?_ ?_ ⟨f, hf, rfl⟩
  · rintro ι _ ⟨f, hf, rfl⟩
    refine ⟨_, (hf.rename Sum.inl).xor (hf.rename Sum.inr), funext fun x => ?_⟩
    simp [disjointProduct, plusMinus, bitSign_xor]
  · rintro ι _ _ ⟨f, hf, rfl⟩
    rw [complexNorm_ofReal, ← noisyNorm_rename _ (Fintype.equivFin ι)]
    exact bounded _ _ (hf.rename (Fintype.equivFin ι))

/-- **ρ*_d = Ω(1/d) if and only if L_{1,k} ≤ O(d)^k.** -/
theorem conjectures_equivalent : ConjecturesEquivalent := by
  have pos {d : ℕ} (hd : 2 ≤ d) : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  constructor
  · rintro ⟨c, hc, radius⟩
    refine ⟨c⁻¹, inv_pos.2 hc, fun n d f hd hf => ?_⟩
    have hρ := div_pos hc (pos hd)
    rw [inv_mul_eq_div, ← inv_div]
    exact levelL1_le_of_noisyNorm_le_one hρ ((noisyNorm_mono _ hρ.le (radius d hd)).trans (booleanRadius_works hd hf))
  · rintro ⟨C, hC, growth⟩
    refine ⟨1 / 2 / C, by positivity, fun d hd => le_booleanRadius hd ?_⟩
    have hb := mul_pos hC (pos hd)
    rw [div_div _ C]
    exact mem_workingRates_of_bounded (div_pos one_half_pos hb).le fun n f hf =>
      noisyNorm_le_two hb (growth n d f hd hf)

end FourierGrowth
