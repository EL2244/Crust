import Proof.Stepanov.Square
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree

/-! # A quadratic form in a numerator and a denominator is not a constant times a square -/
namespace HashToGroup.Proof
open Polynomial Stepanov

variable {F : Type*} [Field F] {n2 n1 n0 : F} {A D : F[X]}

/-- The quadratic n2 t^2 + n1 t + n0 at t = A / D, with the denominator cleared. -/
noncomputable def quadForm (n2 n1 n0 : F) (A D : F[X]) : F[X] :=
  C n2 * A ^ 2 + C n1 * A * D + C n0 * D ^ 2

theorem isCoprime_C_mul {a : F} (ha : a ≠ 0) {f g : F[X]} (h : IsCoprime f g) : IsCoprime (C a * f) g :=
  (isCoprime_mul_unit_left_left (isUnit_C.2 ha.isUnit) _ _).2 h

theorem quadForm_isCoprime_den (h2 : n2 ≠ 0) (h : IsCoprime A D) : IsCoprime (quadForm n2 n1 n0 A D) D := by
  have e : quadForm n2 n1 n0 A D = C n2 * A ^ 2 + D * (C n1 * A + C n0 * D) := by unfold quadForm; ring
  rw [e]
  exact (isCoprime_C_mul h2 h.pow_left).add_mul_left_left _

/-- If A / D is the constant t modulo V and t is no root of the quadratic, the form is prime to V. -/
theorem quadForm_isCoprime_of_value {t : F} {V S : F[X]} (h : IsCoprime A D) (hA : A = C t * D + V * S)
    (ht : n2 * t ^ 2 + n1 * t + n0 ≠ 0) : IsCoprime (quadForm n2 n1 n0 A D) V := by
  have h1 : IsCoprime D V := by
    rw [hA, add_comm, mul_comm (C t)] at h
    exact h.of_add_mul_left_left.of_mul_left_left.symm
  have e : quadForm n2 n1 n0 A D = C (n2 * t ^ 2 + n1 * t + n0) * D ^ 2
      + V * (S * (C n2 * (2 * C t * D + V * S) + C n1 * D)) := by
    unfold quadForm; rw [hA]; simp only [map_add, map_mul, map_pow]; ring
  rw [e]
  exact (isCoprime_C_mul ht h1.pow_left).add_mul_left_left _

/-- If A / D is a root of a cubic without roots in F modulo V, the form is prime to V. -/
theorem quadForm_isCoprime_of_cubic {a b : F} {V : F[X]} (h2 : n2 ≠ 0) (h : IsCoprime A D)
    (hg : ∀ x : F, x ^ 3 + a * x + b ≠ 0) (hV : V ∣ A ^ 3 + C a * A * D ^ 2 + C b * D ^ 3) :
    IsCoprime (quadForm n2 n1 n0 A D) V := by
  have dg : (X ^ 3 + C a * X + C b : F[X]).natDegree = 3 := by compute_degree!
  have dN : (C n2 * X ^ 2 + C n1 * X + C n0 : F[X]).natDegree = 2 := natDegree_quadratic h2
  have hi : Irreducible (X ^ 3 + C a * X + C b : F[X]) :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [dg]; decide) fun x => by simpa using hg x
  have hc : IsCoprime (X ^ 3 + C a * X + C b : F[X]) (C n2 * X ^ 2 + C n1 * X + C n0) :=
    (hi.isCoprime_or_dvd _).resolve_right fun hd => by
      have := natDegree_le_of_dvd hd (ne_zero_of_natDegree_gt (n := 0) (by omega))
      omega
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F)]
  intro z
  by_contra! hz
  obtain ⟨hH, hVz⟩ := hz
  have hD : aeval z D ≠ 0 := (aeval_ne_zero_of_isCoprime (quadForm_isCoprime_den h2 h) z).resolve_left
    (not_not.2 hH)
  obtain ⟨S, hS⟩ := hV
  have h3 := congrArg (aeval z) hS
  simp only [quadForm, map_add, map_mul, map_pow, hVz, zero_mul, aeval_C] at h3 hH
  rcases aeval_ne_zero_of_isCoprime hc (aeval z A / aeval z D) with e | e <;> apply e <;>
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X] <;> field_simp
  · linear_combination h3
  · linear_combination hH

/-- If the form were c r^2, then r would divide A' D - A D' = V R and be prime to V, so divide R, whose
degree is below that of r. -/
theorem not_isConstSq_quadForm {V R : F[X]} (h2 : n2 ≠ 0) (hd : n1 ^ 2 - 4 * n2 * n0 ≠ 0)
    (h : IsCoprime A D) (hD : D.natDegree < A.natDegree) (hR0 : R ≠ 0) (hR : R.natDegree < A.natDegree)
    (hW : derivative A * D - A * derivative D = V * R) (hV : IsCoprime (quadForm n2 n1 n0 A D) V) :
    ¬IsConstSq (quadForm n2 n1 n0 A D) := by
  rintro ⟨c, r, e⟩
  have hL : IsCoprime (quadForm n2 n1 n0 A D) (2 * C n2 * A + C n1 * D) := by
    have e2 : (2 * C n2 * A + C n1 * D) * (2 * C n2 * A + C n1 * D)
        = C (n1 ^ 2 - 4 * n2 * n0) * D ^ 2 + quadForm n2 n1 n0 A D * (4 * C n2) := by
      unfold quadForm; simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
    have := ((isCoprime_C_mul hd ((quadForm_isCoprime_den (n1 := n1) (n0 := n0) h2 h).symm.pow_left
      (m := 2))).add_mul_left_left (4 * C n2)).symm
    rw [← e2] at this
    exact this.of_mul_right_left
  have d1 : r ∣ quadForm n2 n1 n0 A D := ⟨C c * r, by rw [e]; ring⟩
  have d2 : r ∣ derivative (quadForm n2 n1 n0 A D) :=
    ⟨2 * C c * derivative r, by rw [e]; simp [derivative_sq, map_ofNat]; ring⟩
  have d3 : r ∣ ((2 * C n2 * A + C n1 * D) * V) * R := by
    have : ((2 * C n2 * A + C n1 * D) * V) * R
        = D * derivative (quadForm n2 n1 n0 A D) - 2 * derivative D * quadForm n2 n1 n0 A D := by
      rw [mul_assoc, ← hW]; unfold quadForm; simp [derivative_sq, map_ofNat]; ring
    rw [this]
    exact dvd_sub (d2.mul_left _) (d1.mul_left _)
  have d4 := natDegree_le_of_dvd (((hL.mul_right hV).of_isCoprime_of_dvd_left d1).dvd_of_dvd_mul_left d3) hR0
  have g1 : (quadForm n2 n1 n0 A D).natDegree ≤ 2 * r.natDegree := by
    rw [e]; exact (natDegree_C_mul_le _ _).trans natDegree_pow_le
  have g2 : (quadForm n2 n1 n0 A D).natDegree = 2 * A.natDegree := by
    have e3 : quadForm n2 n1 n0 A D = C n2 * A ^ 2 + D * (C n1 * A + C n0 * D) := by unfold quadForm; ring
    have a1 : (C n2 * A ^ 2).natDegree = 2 * A.natDegree := by rw [natDegree_C_mul h2, natDegree_pow]
    have a2 : (C n1 * A + C n0 * D).natDegree ≤ A.natDegree :=
      natDegree_add_le_of_degree_le (natDegree_C_mul_le _ _) ((natDegree_C_mul_le _ _).trans hD.le)
    have a3 := natDegree_mul_le (p := D) (q := C n1 * A + C n0 * D)
    rw [e3, natDegree_add_eq_left_of_natDegree_lt (by omega), a1]
  omega

/-- With D = X E and E(0), A(0), s not zero, (s A + t D) D has a simple root at 0. -/
theorem not_isConstSq_linear {s t : F} {E : F[X]} (hs : s ≠ 0) (hA : A.eval 0 ≠ 0) (hE : E.eval 0 ≠ 0) :
    ¬IsConstSq ((C s * A + C t * (X * E)) * (X * E)) := by
  have e : (C s * A + C t * (X * E)) * (X * E) = (X - C 0) * ((C s * A + C t * (X * E)) * E) := by
    simp; ring
  rw [e]
  exact not_isConstSq_of_simple_root (by simp [hs, hA, hE])

/-- Two quadratics with a common root have resultant zero. -/
theorem resultant_eq_zero {a2 a1 a0 b2 b1 b0 u : F} (ha : a2 * u ^ 2 + a1 * u + a0 = 0)
    (hb : b2 * u ^ 2 + b1 * u + b0 = 0) :
    (a2 * b0 - a0 * b2) ^ 2 - (a2 * b1 - a1 * b2) * (a1 * b0 - a0 * b1) = 0 := by
  have e0 : a0 = -(a2 * u ^ 2 + a1 * u) := by linear_combination ha
  have e1 : b0 = -(b2 * u ^ 2 + b1 * u) := by linear_combination hb
  rw [e0, e1]; ring

end HashToGroup.Proof
