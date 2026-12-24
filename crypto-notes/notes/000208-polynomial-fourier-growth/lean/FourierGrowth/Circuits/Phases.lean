import FourierGrowth.Polynomials
import FourierGrowth.Polynomials.Products
import Shared.Probability.Fourier.CharacterSums
/-!
# Polynomial phases

A polynomial phase is a function e_p(Q) = exp(2πi Q/p), where Q is a polynomial over F_p. Phases have norm at most 1
(Lemma 6.2), and multiplying them does not increase the degree. So their combinations form an algebra, in which the
total weight of a combination bounds its norm.
-/
namespace FourierGrowth
open Finset Cube
open ZMod (stdAddChar)

variable {ι : Type} {p d : ℕ} [Fact p.Prime]

/-! ## Lemma 6.2 -/

theorem two_le_pred_mul (hd : 2 ≤ d) : 2 ≤ (p - 1) * d :=
  hd.trans (Nat.le_mul_of_pos_left d (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt))

/-- The set where Q = a is computed by the polynomial 1 - (Q - a)^(p-1). -/
theorem hasDegree_levelSet {Q : (ι → Bool) → ZMod p} (hQ : HasCubeDegreeLE Q d) (a : ZMod p) :
    HasDegree (ZMod p) (fun x => Q x = a) ((p - 1) * d) :=
  ((HasDegreeLEIn.const 1).sub ((HasDegreeLEIn.sub hQ (.const a)).pow (p - 1))).congr fun x => by
    rw [ZMod.pow_card_sub_one]
    by_cases h : Q x = a <;> simp [h, sub_eq_zero]

/-- A phase is a combination of its level sets, and each of these has a norm of at most twice its mean. -/
theorem complexNorm_phase_le_two [Fintype ι] (hd : 2 ≤ d) {Q : (ι → Bool) → ZMod p} (hQ : HasCubeDegreeLE Q d) :
    complexNorm (rho ((p - 1) * d)) (fun x => stdAddChar (Q x)) ≤ 2 := by
  let levelSet (a : ZMod p) := zeroOne fun x => Q x = a
  have expansion : (fun x => stdAddChar (Q x)) = fun x => ∑ a, stdAddChar a * (levelSet a x : ℂ) := by
    funext x
    simp [levelSet, zeroOne, apply_ite Complex.ofReal]
  calc complexNorm (rho ((p - 1) * d)) (fun x => stdAddChar (Q x))
      ≤ ∑ a, noisyNorm (rho ((p - 1) * d)) (levelSet a) := by
        rw [expansion]
        refine (complexNorm_sum_le (rho_pos (two_le_pred_mul hd)).le _ _).trans_eq ?_
        simp only [complexNorm_const_mul, AddChar.norm_apply, one_mul, complexNorm_ofReal]
    _ ≤ ∑ a, 2 * (unif _).ex (levelSet a) := sum_le_sum fun a _ => by
        rw [two_mul, ← sub_le_iff_le_add]
        exact ((hasDegree_levelSet hQ a).upper_levels_le (two_le_pred_mul hd)).trans (min_le_left _ _)
    _ = 2 := by
        rw [← mul_sum, ← Law.ex_sum]
        simp [levelSet, zeroOne]

/-- **Lemma 6.2.** A polynomial phase of degree d has norm at most 1 at ρ_{(p-1)d}. -/
theorem complexNorm_phase_le_one [Fintype ι] (hd : 2 ≤ d) {Q : (ι → Bool) → ZMod p} (hQ : HasCubeDegreeLE Q d) :
    complexNorm (rho ((p - 1) * d)) (fun x => stdAddChar (Q x)) ≤ 1 := by
  refine complexNorm_le_one_of_bounded
    (fun g => ∃ Q : _ → ZMod p, HasCubeDegreeLE Q d ∧ g = fun x => stdAddChar (Q x)) 2 ?_ ?_ ⟨Q, hQ, rfl⟩
  · rintro ι _ ⟨Q, hQ, rfl⟩
    have copy (e : ι → ι ⊕ ι) : HasCubeDegreeLE (fun x => Q fun i => x (e i)) d :=
      HasDegreeLEIn.comp_affine hQ fun i => hasCubeDegreeLE_bit (e i)
    exact ⟨_, (copy .inl).add (copy .inr), funext fun x => (AddChar.map_add_eq_mul _ _ _).symm⟩
  · rintro ι _ _ ⟨Q, hQ, rfl⟩
    exact complexNorm_phase_le_two hd hQ

/-! ## Combinations of phases -/

/-- The paper's g ∈ B(w): `g` is a combination of phases of degree at most `d` whose coefficients sum to at most `w`
in absolute value. -/
inductive PhaseSum (p d : ℕ) [Fact p.Prime] : ((ι → Bool) → ℂ) → ℝ → Prop
  | phase (α : ℂ) {Q : (ι → Bool) → ZMod p} : HasCubeDegreeLE Q d → PhaseSum p d (fun x => α * stdAddChar (Q x)) ‖α‖
  | add {g g' w w'} : PhaseSum p d g w → PhaseSum p d g' w' → PhaseSum p d (fun x => g x + g' x) (w + w')
  | mono {g w w'} : PhaseSum p d g w → w ≤ w' → PhaseSum p d g w'

namespace PhaseSum
variable {g g' : (ι → Bool) → ℂ} {w w' : ℝ}

theorem congr (h : PhaseSum p d g w) (same : ∀ x, g x = g' x) (le : w ≤ w') : PhaseSum p d g' w' :=
  funext same ▸ h.mono le

theorem const (α : ℂ) : PhaseSum p d (fun _ : ι → Bool => α) ‖α‖ :=
  (phase α (HasDegreeLEIn.const 0)).congr (by simp) le_rfl

/-- Multiplying phases adds their polynomials, so the degree does not grow. -/
theorem mul (h : PhaseSum p d g w) (h' : PhaseSum p d g' w') : PhaseSum p d (fun x => g x * g' x) (w * w') := by
  have nonneg : 0 ≤ w' := by induction h' <;> first | exact norm_nonneg _ | linarith
  induction h with
  | add _ _ left right => exact (left.add right).congr (fun x => (add_mul _ _ _).symm) (add_mul _ _ _).ge
  | mono _ le ih => exact ih.mono (mul_le_mul_of_nonneg_right le nonneg)
  | phase α hQ =>
    clear nonneg
    induction h' with
    | add _ _ left right => exact (left.add right).congr (fun x => (mul_add _ _ _).symm) (mul_add _ _ _).ge
    | mono _ le ih => exact ih.mono (mul_le_mul_of_nonneg_left le (norm_nonneg α))
    | phase β hQ' =>
      exact (phase (α * β) (HasDegreeLEIn.add hQ hQ')).congr
        (fun x => by rw [AddChar.map_add_eq_mul, mul_mul_mul_comm]) (norm_mul α β).le

theorem pow (h : PhaseSum p d g w) (j : ℕ) : PhaseSum p d (fun x => g x ^ j) (w ^ j) := by
  induction j with
  | zero => simpa using const (ι := ι) (p := p) (d := d) 1
  | succ j ih => simpa only [pow_succ] using ih.mul h

theorem sum {J : Type} (s : Finset J) {c w : J → ℝ} {F : J → (ι → Bool) → ℝ} (nonneg : ∀ j, 0 ≤ c j)
    (h : ∀ j ∈ s, PhaseSum p d (fun x => F j x) (w j)) :
    PhaseSum p d (fun x => (∑ j ∈ s, c j * F j x : ℝ)) (∑ j ∈ s, c j * w j) := by
  induction s using Finset.cons_induction with
  | empty => simpa using const (ι := ι) (p := p) (d := d) 0
  | cons j s _ ih =>
    rw [forall_mem_cons] at h
    exact (((const (c j)).mul h.1).add (ih h.2)).congr (by simp) (by simp [abs_of_nonneg (nonneg j)])

theorem mean {J : Type} (μ : Law J) {F : J → (ι → Bool) → ℝ} (h : ∀ j ∈ μ.support, PhaseSum p d (fun x => F j x) w) :
    PhaseSum p d (fun x => (μ.ex fun j => F j x : ℝ)) w :=
  (sum μ.support μ.mass_nonneg h).congr (fun x => by rw [μ.ex_eq_sum_support])
    (by rw [← sum_mul, μ.sum_support_mass, one_mul])

/-- The weight of a combination bounds its norm. -/
theorem complexNorm_le [Fintype ι] (h : PhaseSum p d g w) (hd : 2 ≤ d) : complexNorm (rho ((p - 1) * d)) g ≤ w := by
  induction h with
  | phase α hQ =>
    rw [complexNorm_const_mul]
    exact mul_le_of_le_one_right (norm_nonneg α) (complexNorm_phase_le_one hd hQ)
  | add _ _ left right => exact (complexNorm_add_le (rho_pos (two_le_pred_mul hd)).le _ _).trans (add_le_add left right)
  | mono _ le ih => exact ih.trans le

end PhaseSum

/-! ## Signs as combinations of phases -/

open Real in
/-- Some p-th root of unity is within an angle 2γ ≤ π/3 of -1. -/
theorem exists_root_near_neg_one (p : ℕ) [Fact p.Prime] :
    ∃ (a : ZMod p) (γ : ℝ), 0 ≤ γ ∧ γ ≤ π / 6 ∧ stdAddChar a * Complex.exp (γ * .I) ^ 2 = -1 := by
  have two := (Fact.out : p.Prime).two_le
  obtain ⟨a, below, above⟩ : ∃ a : ℤ, 2 * a ≤ p ∧ p ≤ 3 * a := ⟨p / 2, by omega, by omega⟩
  have pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have half : (a / p : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ pos two_pos]
    exact_mod_cast (by omega : a * 2 ≤ 1 * p)
  have third : 1 / 3 ≤ (a / p : ℝ) := by
    rw [div_le_div_iff₀ three_pos pos]
    exact_mod_cast (by omega : 1 * p ≤ a * 3)
  refine ⟨a, π * (1 / 2 - a / p), by nlinarith [pi_pos], by nlinarith [pi_pos], ?_⟩
  rw [ZMod.stdAddChar_coe, sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

/-- If `f` has degree d, then (-1)^f is a combination of two phases of degree d, with weight at most 2/√3. -/
theorem HasDegree.phaseSum {f : (ι → Bool) → Bool} (hf : HasDegree (ZMod p) f d) :
    PhaseSum p d (fun x => plusMinus f x) (2 / √3) := by
  obtain ⟨a, γ, nonneg, small, root⟩ := exists_root_near_neg_one p
  have cos_ge : √3 / 2 ≤ Real.cos γ :=
    Real.cos_pi_div_six ▸ Real.cos_le_cos_of_nonneg_of_le_pi nonneg (by linarith [Real.pi_pos]) small
  have cos_pos : 0 < Real.cos γ := lt_of_lt_of_le (by positivity) cos_ge
  have unit := Complex.norm_exp_ofReal_mul_I γ
  have two_cos : Complex.exp (γ * .I) + (Complex.exp (γ * .I))⁻¹ = (2 * Real.cos γ : ℝ) := by
    push_cast
    rw [Complex.two_cos, neg_mul, Complex.exp_neg]
  generalize Complex.exp (γ * .I) = z at root unit two_cos
  have hz : z ≠ 0 := by rintro rfl; simp at unit
  have length : ‖z + z⁻¹‖ = 2 * Real.cos γ := by rw [two_cos, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum : z + z⁻¹ ≠ 0 := norm_pos_iff.1 (by linarith)
  have at_a : stdAddChar a = -1 / z ^ 2 := eq_div_of_mul_eq (pow_ne_zero 2 hz) root
  have at_neg : stdAddChar (-a) = -z ^ 2 := by
    have inverse : stdAddChar (-a) * stdAddChar a = 1 := by rw [← AddChar.map_add_eq_mul]; simp
    linear_combination stdAddChar (-a) * root - z ^ 2 * inverse
  -- With z = exp(iγ), we have (z + 1/z) (-1)^f = z e_p(a f) + e_p(-a f) / z.
  refine ((PhaseSum.const (z + z⁻¹)⁻¹).mul ((PhaseSum.phase z (HasDegreeLEIn.const_mul a hf)).add
    (.phase z⁻¹ (HasDegreeLEIn.const_mul (-a) hf)))).congr (fun x => ?_) ?_
  · rw [inv_mul_eq_iff_eq_mul₀ hsum, plusMinus]
    cases f x
    · simp
    · simp only [ite_true, mul_one, at_a, at_neg, bitSign_true]
      push_cast
      field_simp
      ring
  · rw [norm_inv, norm_inv, length, unit, inv_one, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

end FourierGrowth
