import Foundations.Program.PathSum
import Foundations.Extra

/-! # Path sums and triangular matrices

The linear algebra in the proof of Lemma 12.35. Over F₂, the nodes of the branching program with the edge labels A form
the first row of the inverse of the matrix 1 + A. So the path sum is unchanged by multiplying on the left by a
unitriangular matrix with trivial last column, and on the right by one with trivial first row (`pathSum_unitri_mul`). -/

open scoped Classical

noncomputable section

namespace Pke.Alg

open Matrix

variable {B : ℕ}

/-- The sum of the identity matrix and the part of `A` strictly above the diagonal. -/
def unitri (A : Fin (B + 1) → Fin (B + 1) → F2) : Matrix (Fin (B + 1)) (Fin (B + 1)) F2 :=
  Matrix.of fun u v => (if u = v then 1 else 0) + if u < v then A u v else 0

variable {A C D : Fin (B + 1) → Fin (B + 1) → F2} {u v : Fin (B + 1)}

theorem unitri_apply (A : Fin (B + 1) → Fin (B + 1) → F2) (u v : Fin (B + 1)) :
    unitri A u v = (if u = v then 1 else 0) + if u < v then A u v else 0 := rfl

theorem unitri_of_lt (h : u < v) : unitri A u v = A u v := by simp [unitri_apply, h, h.ne]

@[simp] theorem unitri_self : unitri A u u = 1 := by simp [unitri_apply]

theorem unitri_of_gt (h : v < u) : unitri A u v = 0 := by simp [unitri_apply, h.ne', h.not_gt]

/-- Unitriangular matrices are closed under multiplication. -/
theorem unitri_mul (A C : Fin (B + 1) → Fin (B + 1) → F2) :
    unitri (fun u v => (unitri A * unitri C) u v) = unitri A * unitri C := by
  ext u v
  rcases lt_trichotomy u v with h | rfl | h
  · exact unitri_of_lt h
  · rw [unitri_self, Matrix.mul_apply, Finset.sum_eq_single u]
    · simp
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [unitri_of_gt h, zero_mul]
      · rw [unitri_of_gt (A := C) h, mul_zero]
    · simp
  · rw [unitri_of_gt h, Matrix.mul_apply, eq_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k u with hk | hk
    · rw [unitri_of_gt hk, zero_mul]
    · rw [unitri_of_gt (A := C) (h.trans_le hk), mul_zero]

/-- An entry of the row vector p(1 + A). -/
theorem vecMul_unitri_apply (p : Fin (B + 1) → F2) (A : Fin (B + 1) → Fin (B + 1) → F2) (v : Fin (B + 1)) :
    (p ᵥ* unitri A) v = p v + ∑ u ∈ Finset.Iio v, p u * A u v := by
  simp only [Matrix.vecMul, dotProduct, unitri_apply, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_filter]
  congr 2
  ext u
  simp

/-- The equation `p (1 + A) = e₀` has exactly one solution, the vector of node sums. -/
theorem vecMul_unitri_eq_single_iff (p : Fin (B + 1) → F2) : p ᵥ* unitri A = Pi.single 0 1 ↔ nodeSum A = p := by
  have hIio : Finset.Iio (0 : Fin (B + 1)) = ∅ := by ext u; simp
  constructor
  · intro h
    refine nodeSum_unique A p ?_ fun v hv => ?_
    · simpa [vecMul_unitri_apply, hIio] using congrFun h 0
    · have hv' := congrFun h v
      rw [vecMul_unitri_apply, Pi.single_eq_of_ne hv] at hv'
      exact CharTwo.add_eq_zero.1 hv'
  · rintro rfl
    funext v
    rw [vecMul_unitri_apply]
    by_cases hv : v = 0
    · simp [hv, hIio]
    · rw [Pi.single_eq_of_ne hv, ← nodeSum_of_ne A hv, CharTwo.add_self_eq_zero]

/-- If the first row of a matrix carries no labels, its vector of node sums is `e₀`. -/
theorem nodeSum_eq_single (hD : ∀ v, 0 < v → D 0 v = 0) : nodeSum D = Pi.single 0 1 := by
  refine nodeSum_unique D _ (Pi.single_eq_same _ _) fun v hv => ?_
  rw [Pi.single_eq_of_ne hv, eq_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = 0
  · rw [hu, hD v (Fin.pos_iff_ne_zero.2 hv), mul_zero]
  · rw [Pi.single_eq_of_ne hu, zero_mul]

/-- If the last column of `C` and the first row of `D` carry no labels, then
`1 + A ↦ (1 + C) (1 + A) (1 + D)` leaves the path sum unchanged. -/
theorem pathSum_unitri_mul (A : Fin (B + 1) → Fin (B + 1) → F2) (hC : ∀ u, u < Fin.last B → C u (Fin.last B) = 0)
    (hD : ∀ v, 0 < v → D 0 v = 0) :
    pathSum (fun u v => (unitri C * unitri A * unitri D) u v) = pathSum A := by
  -- The nodes p of the product solve p(1 + C)(1 + A)(1 + D) = e₀.
  set p := nodeSum fun u v => (unitri C * unitri A * unitri D) u v with hp
  have hM : unitri (fun u v => (unitri C * unitri A * unitri D) u v) = unitri C * unitri A * unitri D := by
    rw [← unitri_mul C A, unitri_mul]
  have h1 : (p ᵥ* unitri C) ᵥ* unitri A ᵥ* unitri D = Pi.single 0 1 := by
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← hM]
    exact (vecMul_unitri_eq_single_iff p).2 rfl
  -- The factor 1 + D can be dropped, since its first row is e₀.
  have h2 : (p ᵥ* unitri C) ᵥ* unitri A = Pi.single 0 1 := by
    rw [← (vecMul_unitri_eq_single_iff _).1 h1, nodeSum_eq_single hD]
  -- So p(1 + C) is the vector of the nodes of A, and it has the same last entry as p.
  rw [pathSum, pathSum, (vecMul_unitri_eq_single_iff _).1 h2, vecMul_unitri_apply, ← hp,
    Finset.sum_eq_zero fun u hu => by rw [hC u (Finset.mem_Iio.1 hu), mul_zero], add_zero]

end Pke.Alg
