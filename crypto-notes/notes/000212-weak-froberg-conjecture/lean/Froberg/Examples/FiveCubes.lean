import Froberg.Background.Forms
import Froberg.Examples.Functionals
/-!
# Five cubes of linear forms in three variables

The coefficient vectors of five linear forms lie on a conic Q. Let Δ = Q(∂) be the corresponding differential
operator of order two. If the coefficients of ℓ lie on the conic, then Δ² annihilates ℓ³ m for every linear form
m. If they do not, then Δ² ℓ⁴ ≠ 0. So the five cubes leave something in degree 4.
-/
noncomputable section
namespace Froberg.Examples
open MvPolynomial

/-! ## Linear forms -/

/-- The partial derivatives of `ℓ` are the constants `u a`. For a linear form these are its coefficients. -/
def HasGradient (ℓ : Poly ℂ 3) (u : Fin 3 → ℂ) : Prop := ∀ a, pderiv a ℓ = C (u a)

variable {ℓ m : Poly ℂ 3} {u w : Fin 3 → ℂ}

theorem exists_gradient (h : IsHomogeneous ℓ 1) : ∃ u, HasGradient ℓ u :=
  ⟨_, fun a => totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (h.pderiv (i := a)).totalDegree_le)⟩

theorem exists_linear_form (u : Fin 3 → ℂ) : ∃ ℓ, IsHomogeneous ℓ 1 ∧ HasGradient ℓ u :=
  ⟨∑ j, C (u j) * X j, .sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j, fun a => by simp [Pi.single_apply]⟩

theorem HasGradient.pow (h : HasGradient ℓ u) (a : Fin 3) (k : ℕ) :
    pderiv a (ℓ ^ (k + 1)) = ((k + 1) * u a) • ℓ ^ k := by
  rw [pderiv_pow, h a, smul_eq_C_mul, map_mul, map_add, map_natCast, map_one, Nat.add_sub_cancel, Nat.cast_succ]
  ring

theorem HasGradient.pow_mul (h : HasGradient ℓ u) (hm : HasGradient m w) (a : Fin 3) (k : ℕ) :
    pderiv a (ℓ ^ (k + 1) * m) = ((k + 1) * u a) • (ℓ ^ k * m) + w a • ℓ ^ (k + 1) := by
  rw [pderiv_mul, h.pow, hm a, smul_mul_assoc, mul_comm _ (C (w a)), C_mul']

/-! ## Conics, and their differential operators -/

/-- The two variables in each of the six monomials of degree two. -/
def factors : Fin 6 → Fin 3 × Fin 3
  | 0 => (0, 0) | 1 => (1, 1) | 2 => (2, 2) | 3 => (0, 1) | 4 => (0, 2) | 5 => (1, 2)

/-- The quadratic form Q with the coefficients `b`. -/
def conic (b : Fin 6 → ℂ) (u : Fin 3 → ℂ) : ℂ := ∑ k, u (factors k).1 * u (factors k).2 * b k

/-- Five points lie on a conic, since they impose five linear conditions on six coefficients. -/
theorem exists_conic (u : Fin 5 → Fin 3 → ℂ) : ∃ b, (∀ i, conic b (u i) = 0) ∧ ∃ v, conic b v ≠ 0 := by
  obtain ⟨b, nonzero, through⟩ := Matrix.exists_ne_zero_mulVec_eq_zero_of_card_lt
    (Matrix.of fun i k => u i (factors k).1 * u i (factors k).2) (by simp)
  refine ⟨b, congrFun through, not_forall.1 fun zero => nonzero (funext fun k => ?_)⟩
  have value (x y t : ℂ) : x * x * b 0 + y * y * b 1 + t * t * b 2 + x * y * b 3 + x * t * b 4 + y * t * b 5 = 0 := by
    have := zero ![x, y, t]
    rwa [conic, Fin.sum_univ_six] at this
  rw [Pi.zero_apply]
  match k with
  | 0 => linear_combination value 1 0 0
  | 1 => linear_combination value 0 1 0
  | 2 => linear_combination value 0 0 1
  | 3 => linear_combination value 1 1 0 - value 1 0 0 - value 0 1 0
  | 4 => linear_combination value 1 0 1 - value 1 0 0 - value 0 0 1
  | 5 => linear_combination value 0 1 1 - value 0 1 0 - value 0 0 1

/-- The operator Δ = Q(∂). -/
def laplacian (b : Fin 6 → ℂ) : Poly ℂ 3 →ₗ[ℂ] Poly ℂ 3 :=
  ∑ k, b k • ((pderiv (factors k).1).toLinearMap ∘ₗ (pderiv (factors k).2).toLinearMap)

theorem laplacian_apply (b : Fin 6 → ℂ) (p : Poly ℂ 3) :
    laplacian b p = ∑ k, b k • pderiv (factors k).1 (pderiv (factors k).2 p) := LinearMap.sum_apply _ _ _

theorem HasGradient.laplacian_pow (h : HasGradient ℓ u) (b : Fin 6 → ℂ) (k : ℕ) :
    laplacian b (ℓ ^ (k + 2)) = ((k + 2) * (k + 1) * conic b u) • ℓ ^ k := by
  rw [laplacian_apply, conic, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.pow _ (k + 1), Derivation.map_smul, h.pow, Nat.cast_succ]
  module

/-- If the coefficients of ℓ lie on the conic, then Δ (ℓ³ m) is a multiple of ℓ², which Δ annihilates. -/
theorem HasGradient.laplacian_laplacian (h : HasGradient ℓ u) (hm : HasGradient m w) {b : Fin 6 → ℂ}
    (on_conic : conic b u = 0) : laplacian b (laplacian b (ℓ ^ 3 * m)) = 0 := by
  have once : laplacian b (ℓ ^ 3 * m) = (6 * conic b u) • (ℓ ^ 1 * m) +
      (∑ k, 3 * (u (factors k).1 * w (factors k).2 + w (factors k).1 * u (factors k).2) * b k) • ℓ ^ 2 := by
    rw [laplacian_apply, conic, Finset.mul_sum, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h.pow_mul hm _ 2, map_add, Derivation.map_smul, Derivation.map_smul, h.pow_mul hm _ 1, h.pow _ 2]
    push_cast
    module
  simp [once, on_conic, h.laplacian_pow b 0]

/-- Five cubes of linear forms never generate all forms of degree 4. -/
theorem five_cubes_leave_something (ℓ : Fin 5 → Poly ℂ 3) (linear : ∀ i, IsHomogeneous (ℓ i) 1) :
    1 ≤ PowerSeries.coeff 4 (hilbertSeries (Poly.forms ℂ 3) fun i => ℓ i ^ 3) := by
  choose u hu using fun i => exists_gradient (linear i)
  obtain ⟨b, on_conic, v, off_conic⟩ := exists_conic u
  obtain ⟨m, hm, gradient⟩ := exists_linear_form v
  refine one_le_coeff_hilbertSeries (d := 3) (c := 1) (forms := Poly.forms ℂ 3) (fun i => (linear i).pow 3)
    (laplacian b ∘ₗ laplacian b) (fun i a ha => ?_) (hm.pow 4) ?_
  · obtain ⟨w, hw⟩ := exists_gradient ha
    rw [LinearMap.comp_apply, (hu i).laplacian_laplacian hw (on_conic i)]
  · rw [LinearMap.comp_apply, gradient.laplacian_pow b 2, map_smul, gradient.laplacian_pow b 0, smul_smul, pow_zero,
      smul_eq_C_mul, mul_one, Ne, C_eq_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) off_conic) (mul_ne_zero (by norm_num) off_conic)

end Froberg.Examples
