import PolynomialFactoring.Arithmetic.Quotient

/-!
# Polynomials over an extension

A polynomial `g` over `R[z] / (h)` is `∑ gⱼ zʲ` for polynomials `gⱼ` over `R`, its coordinates. It vanishes at an
element of `R` exactly when they all do.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial

section

variable {R : Type} [CommRing R] {h : R[X]}

theorem remainder_eq (monic : h.Monic) (x : AdjoinRoot h) : remainder x = AdjoinRoot.modByMonicHom monic x := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [remainder_mk monic, AdjoinRoot.modByMonicHom_mk]

theorem exists_coeff_remainder_ne_zero (monic : h.Monic) {x : AdjoinRoot h} (ne : x ≠ 0) :
    ∃ j ≤ h.natDegree, (remainder x).coeff j ≠ 0 :=
  ⟨_, natDegree_remainder_le monic x, leadingCoeff_ne_zero.2 fun zero => ne (by rw [← mk_remainder x, zero, map_zero])⟩

/-- The coefficient of `zʲ` in a polynomial over `R[z] / (h)`. -/
def coordinate (g : (AdjoinRoot h)[X]) (j : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (g.natDegree + 1), C ((remainder (g.coeff i)).coeff j) * X ^ i

theorem eval_coordinate (monic : h.Monic) (g : (AdjoinRoot h)[X]) (j : ℕ) (x : R) :
    (coordinate g j).eval x = (remainder (g.eval (AdjoinRoot.of h x))).coeff j := by
  rw [coordinate, eval_finsetSum, eval_eq_sum_range (p := g), remainder_eq monic, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_pow, ← AdjoinRoot.algebraMap_eq, mul_comm (g.coeff i), ← Algebra.smul_def, map_smul, remainder_eq monic]
  simp only [eval_mul, eval_C, eval_pow, eval_X, coeff_smul, smul_eq_mul, mul_comm]

theorem natDegree_coordinate_le (g : (AdjoinRoot h)[X]) (j : ℕ) : (coordinate g j).natDegree ≤ g.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun _ hi => (natDegree_C_mul_X_pow_le ..).trans (Finset.mem_range_succ_iff.1 hi)

theorem exists_coordinate_ne_zero (monic : h.Monic) {g : (AdjoinRoot h)[X]} (ne : g ≠ 0) :
    ∃ j ≤ h.natDegree, coordinate g j ≠ 0 := by
  obtain ⟨j, hj, ne⟩ := exists_coeff_remainder_ne_zero monic (leadingCoeff_ne_zero.2 ne)
  refine ⟨j, hj, fun zero => ne ?_⟩
  simpa [coordinate] using congrArg (coeff · g.natDegree) zero

end

@[effective] protected theorem PTime.coordinate {α : Type} {e : α → Tree} {R : α → Type} [∀ a, Coded (R a)]
    [∀ a, CommRing (R a)] {h : ∀ a, (R a)[X]} {g : ∀ a, (AdjoinRoot (h a))[X]} {j : α → ℕ} (hR : Effective e R)
    (hh : Modulus e h) (hg : PTime e g) (hj : PTime e j) : PTime e fun a => coordinate (g a) (j a) := by
  effective

end PolynomialFactoring
