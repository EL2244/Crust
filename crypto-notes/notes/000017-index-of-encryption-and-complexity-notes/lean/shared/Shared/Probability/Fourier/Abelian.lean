import Shared.Probability.Fourier.CharacterSums
import Shared.Probability.Fourier.ComplexMean
import Shared.Probability.LeftoverHash

/-!
# The Fourier transform on a finite abelian group

Sums run over all characters. On `Rⁿ`, `AddChar.IsPrimitive.sum_comp_dot` turns them into sums over vectors.
-/

noncomputable section

open Finset ComplexConjugate

variable {α G H R ι κ : Type*} [AddCommGroup G]

namespace AddChar

variable [Fintype G]

theorem coeff_eq_cex (f : G → ℂ) (ψ : AddChar G ℂ) : coeff f ψ = (unif G).cex fun x => f x * conj (ψ x) :=
  (cex_unif G _).symm
theorem coeff_one (f : G → ℂ) : coeff f 1 = (unif G).cex f := by simp [coeff_eq_cex]
theorem coeff_add (f g : G → ℂ) (ψ) : coeff (fun x => f x + g x) ψ = coeff f ψ + coeff g ψ := by
  simp only [coeff_eq_cex, add_mul, Law.cex_add]
theorem coeff_sub (f g : G → ℂ) (ψ) : coeff (fun x => f x - g x) ψ = coeff f ψ - coeff g ψ := by
  simp only [coeff_eq_cex, sub_mul, Law.cex_sub]
theorem coeff_const_mul (c : ℂ) (f : G → ℂ) (ψ) : coeff (fun x => c * f x) ψ = c * coeff f ψ := by
  simp only [coeff_eq_cex, mul_assoc, Law.cex_const_mul]
theorem coeff_sum (s : Finset κ) (f : κ → G → ℂ) (ψ) : coeff (fun x => ∑ k ∈ s, f k x) ψ = ∑ k ∈ s, coeff (f k) ψ := by
  simp only [coeff_eq_cex, sum_mul, Law.cex_sum]
theorem coeff_cex (μ : Law κ) (f : κ → G → ℂ) (ψ) :
    coeff (fun x => μ.cex fun k => f k x) ψ = μ.cex fun k => coeff (f k) ψ := by
  simp only [μ.cex_eq_sum_support, coeff_sum, coeff_const_mul]
theorem norm_coeff_le (f : G → ℂ) (ψ) : ‖coeff f ψ‖ ≤ (unif G).ex fun x => ‖f x‖ := by
  simpa [coeff_eq_cex] using (unif G).norm_cex_le fun x => f x * conj (ψ x)
theorem coeff_addChar (χ ψ : AddChar G ℂ) [Decidable (χ = ψ)] : coeff (fun x => χ x) ψ = if χ = ψ then 1 else 0 := by
  rw [coeff, sum_mul_conj]
  split_ifs <;> simp
theorem coeff_sum_mul (c : AddChar G ℂ → ℂ) (ψ : AddChar G ℂ) : coeff (fun x => ∑ χ, c χ * χ x) ψ = c ψ := by
  classical
  simp [coeff_sum, coeff_const_mul, coeff_addChar]
/-- Fourier inversion. -/
theorem sum_coeff_mul (f : G → ℂ) (x : G) : ∑ ψ, coeff f ψ * ψ x = f x := by
  classical
  simp only [coeff, div_mul_eq_mul_div, ← sum_div, sum_mul, mul_assoc, mul_comm (conj _), ← map_sub_eq_mul_conj]
  rw [sum_comm]
  simp [← mul_sum, sum_apply_eq_ite, sub_eq_zero]
theorem ext_coeff {f g : G → ℂ} (h : ∀ ψ, coeff f ψ = coeff g ψ) : f = g :=
  funext fun x => by simp only [← sum_coeff_mul f x, ← sum_coeff_mul g x, h]
/-- Plancherel's identity. -/
theorem plancherel (f g : G → ℂ) : ∑ ψ, coeff f ψ * conj (coeff g ψ) = (unif G).cex fun x => f x * conj (g x) := by
  conv_rhs =>
    simp only [← sum_coeff_mul g, map_sum, map_mul, mul_sum, mul_left_comm (f _), Law.cex_sum, Law.cex_const_mul]
  exact sum_congr rfl fun ψ _ => by rw [mul_comm, coeff_eq_cex f]
/-- Parseval's identity. -/
theorem parseval (f : G → ℂ) : ∑ ψ, ‖coeff f ψ‖ ^ 2 = (unif G).ex fun x => ‖f x‖ ^ 2 := by
  have h := plancherel f f
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, Law.cex_ofReal, ← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h
/-- Parseval's identity for character sums that are not normalized. -/
theorem parseval_sum (f : G → ℂ) : ∑ ψ : AddChar G ℂ, ‖∑ x, f x * ψ x‖ ^ 2 = Fintype.card G * ∑ x, ‖f x‖ ^ 2 := by
  have ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := parseval f
  rw [← Fintype.sum_bijective _ inv_involutive.bijective _ _ fun _ => rfl, ex_unif] at h
  simp only [coeff, inv_apply, map_neg_eq_conj, Complex.conj_conj, norm_div, div_pow, ← sum_div, Complex.norm_natCast] at h
  rw [(div_eq_iff (pow_ne_zero 2 ne)).1 h]
  field_simp
theorem coeff_comp_add (f : G → ℂ) (a : G) (ψ) : coeff (fun x => f (x + a)) ψ = ψ a * coeff f ψ := by
  rw [← coeff_sum_mul (fun χ => χ a * coeff f χ) ψ]
  refine congrArg (coeff · ψ) (funext fun x => (sum_coeff_mul f _).symm.trans (sum_congr rfl fun χ _ => ?_))
  rw [map_add_eq_mul]
  ring
/-- The transform turns convolution into multiplication. -/
theorem coeff_convolution (f g : G → ℂ) (ψ : AddChar G ℂ) :
    coeff (fun x => (unif G).cex fun a => f a * g (x - a)) ψ = coeff f ψ * coeff g ψ := by
  simp only [coeff_cex, coeff_const_mul, sub_eq_add_neg, coeff_comp_add, ← mul_assoc, Law.cex_mul_const, map_neg_eq_conj,
    ← coeff_eq_cex]
open Classical in
/-- A character sums to zero over a subgroup, unless it is trivial there. The subgroup is given as an image. -/
theorem sum_comp_eq_ite [AddCommGroup H] [Fintype H] (e : H →+ G) (ψ : AddChar G ℂ) :
    ∑ h, ψ (e h) = if ∀ h, ψ (e h) = 1 then (Fintype.card H : ℂ) else 0 := by
  simpa only [eq_one_iff, compAddMonoidHom_apply] using sum_eq_ite_eq_one (ψ.compAddMonoidHom e)
open Classical in
/-- Poisson summation, over a coset of the image of `e`. -/
theorem poisson_summation [AddCommGroup H] [Fintype H] (e : H →+ G) (f : G → ℂ) (a : G) :
    ∑ h, f (a + e h) = Fintype.card H * ∑ ψ : AddChar G ℂ with ∀ h, ψ (e h) = 1, coeff f ψ * ψ a := by
  conv_lhs => simp only [← sum_coeff_mul f, map_add_eq_mul, ← mul_assoc]
  rw [sum_comm, sum_filter, mul_sum]
  refine sum_congr rfl fun ψ _ => ?_
  rw [← mul_sum, sum_comp_eq_ite]
  split_ifs <;> ring

end AddChar

/-! ## Characteristic functions -/

namespace Law

@[simp] theorem charFun_one (μ : Law G) : μ.charFun 1 = 1 := μ.cex_const 1
theorem charFun_pure (a : G) (ψ : AddChar G ℂ) : (Law.pure a).charFun ψ = ψ a := rfl
theorem charFun_bind (μ : Law α) (f : α → Law G) (ψ) : (μ.bind f).charFun ψ = μ.cex fun a => (f a).charFun ψ := rfl
theorem charFun_map (μ : Law α) (f : α → G) (ψ : AddChar G ℂ) : (μ.map f).charFun ψ = μ.cex fun a => ψ (f a) := rfl
theorem norm_charFun_le_one [Finite G] (μ : Law G) (ψ : AddChar G ℂ) : ‖μ.charFun ψ‖ ≤ 1 :=
  (μ.norm_cex_le ψ).trans_eq (by simp)
theorem charFun_inv [Finite G] (μ : Law G) (ψ : AddChar G ℂ) : μ.charFun ψ⁻¹ = conj (μ.charFun ψ) :=
  (μ.cex_congr ψ.map_neg_eq_conj).trans (μ.conj_cex ψ).symm
/-- The characteristic functions of independent summands multiply. -/
theorem charFun_add (μ ν : Law G) (ψ : AddChar G ℂ) :
    (μ.bind fun a => ν.map fun b => a + b).charFun ψ = μ.charFun ψ * ν.charFun ψ := by
  simp only [charFun, cex_bind, cex_map, AddChar.map_add_eq_mul, cex_const_mul, cex_mul_const]
theorem charFun_sum [Fintype κ] (μ : κ → Law G) (ψ : AddChar G ℂ) :
    ((pi μ).map fun x => ∑ k, x k).charFun ψ = ∏ k, (μ k).charFun ψ := by
  simp only [charFun_map, AddChar.map_sum_eq_prod]
  exact cex_pi_prod μ fun _ => ψ
theorem charFun_pi_dot [CommRing R] [Fintype ι] (μ : ι → Law R) (ψ : AddChar R ℂ) (y : ι → R) :
    (pi μ).charFun (ψ.dot y) = ∏ i, (μ i).charFun (ψ.mulShift (y i)) :=
  (cex_congr (pi μ) fun x => ψ.map_sum_eq_prod univ fun i => y i * x i).trans (cex_pi_prod μ fun i => ψ.mulShift (y i))

variable [Fintype G]

theorem cex_eq_sum_coeff_mul_charFun (μ : Law G) (f : G → ℂ) : μ.cex f = ∑ ψ, AddChar.coeff f ψ * μ.charFun ψ := by
  simp only [charFun, ← cex_const_mul, ← cex_sum, AddChar.sum_coeff_mul]
/-- A law is determined by its characteristic function. -/
theorem ext_charFun {μ ν : Law G} (h : ∀ ψ, μ.charFun ψ = ν.charFun ψ) : μ = ν := ext' fun φ =>
  Complex.ofReal_injective (by simp only [← cex_ofReal, cex_eq_sum_coeff_mul_charFun, h])
theorem mass_eq_sum_charFun (μ : Law G) (a : G) :
    (μ.mass a : ℂ) = (∑ ψ, μ.charFun ψ * conj (ψ a)) / Fintype.card G := by
  classical
  simp only [charFun, ← cex_mul_const, ← cex_sum, ← AddChar.map_sub_eq_mul_conj, AddChar.sum_apply_eq_ite, sub_eq_zero]
  simp [cex_eq_sum_mass]
/-- Parseval's identity for a law. -/
theorem sum_norm_charFun_sq (μ : Law G) : ∑ ψ, ‖μ.charFun ψ‖ ^ 2 = Fintype.card G * μ.collision := by
  simp only [charFun, cex_eq_sum_mass, AddChar.parseval_sum, collision_eq_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
/-- The XOR lemma for an abelian group. The term `-1` removes the trivial character. -/
theorem statDist_unif_sq_le_sum_charFun (μ : Law G) : (2 * statDist μ (unif G)) ^ 2 ≤ ∑ ψ, ‖μ.charFun ψ‖ ^ 2 - 1 :=
  μ.sum_norm_charFun_sq ▸ statDist_unif_sq_le_collision μ
theorem close_unif_of_norm_charFun_le {μ : Law G} {ε : ℝ} (nonneg : 0 ≤ ε) (h : ∀ ψ, ψ ≠ 1 → ‖μ.charFun ψ‖ ≤ ε) :
    Close (√(Fintype.card G) * ε / 2) μ (unif G) := by
  classical
  rw [← statDist_le_iff, le_div_iff₀' two_pos, ← Real.sqrt_sq nonneg, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.le_sqrt_of_sq_le (μ.statDist_unif_sq_le_sum_charFun.trans ?_)
  rw [← add_sum_erase _ _ (mem_univ 1), charFun_one, norm_one, one_pow, add_sub_cancel_left]
  refine (sum_le_sum fun ψ hψ => pow_le_pow_left₀ (norm_nonneg _) (h ψ (ne_of_mem_erase hψ)) 2).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg ε).trans_eq (by simp)

end Law

theorem charFun_unif [Fintype G] (ψ : AddChar G ℂ) [Decidable (ψ = 1)] : (unif G).charFun ψ = if ψ = 1 then 1 else 0 := by
  rw [Law.charFun, cex_unif, AddChar.sum_eq_ite_eq_one]
  split_ifs <;> simp

/-! ## Vectors over a finite ring -/

namespace AddChar.IsPrimitive

variable [CommRing R] [Fintype R] [Fintype ι] [DecidableEq ι] {ψ : AddChar R ℂ} (h : ψ.IsPrimitive)
include h

theorem sum_coeff_mul (f : (ι → R) → ℂ) (x : ι → R) : ∑ y, coeff f (ψ.dot y) * ψ (y ⬝ᵥ x) = f x :=
  (h.sum_comp_dot fun χ => coeff f χ * χ x).trans (AddChar.sum_coeff_mul f x)
theorem parseval (f : (ι → R) → ℂ) : ∑ y, ‖coeff f (ψ.dot y)‖ ^ 2 = (unif (ι → R)).ex fun x => ‖f x‖ ^ 2 :=
  (h.sum_comp_dot fun χ => ‖coeff f χ‖ ^ 2).trans (AddChar.parseval f)
theorem parseval_sum (f : (ι → R) → ℂ) :
    ∑ y, ‖∑ x, f x * ψ (y ⬝ᵥ x)‖ ^ 2 = (Fintype.card R : ℝ) ^ Fintype.card ι * ∑ x, ‖f x‖ ^ 2 :=
  ((h.sum_comp_dot fun χ => ‖∑ x, f x * χ x‖ ^ 2).trans (AddChar.parseval_sum f)).trans (by simp)
theorem statDist_unif_sq_le [DecidableEq R] (μ : Law (ι → R)) :
    (2 * statDist μ (unif (ι → R))) ^ 2 ≤ ∑ y ∈ univ.erase 0, ‖μ.charFun (ψ.dot y)‖ ^ 2 := by
  rw [sum_erase_eq_sub (mem_univ 0), h.sum_comp_dot fun χ => ‖μ.charFun χ‖ ^ 2, dot_zero, Law.charFun_one, norm_one, one_pow]
  exact μ.statDist_unif_sq_le_sum_charFun

end AddChar.IsPrimitive
