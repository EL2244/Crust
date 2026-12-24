import LatticeGap.LatticeAlgorithms.Triangular
/-!
# Gram–Schmidt orthogonalization

Everything is computed from the Gram matrix `G` of the basis. Each orthogonalized vector is the solution of a linear
system, so no recursion is needed.
-/
noncomputable section
namespace LatticeGap.LLL
open Matrix Finset

variable {n : ℕ}

/-- The squared length of the vector with coordinates `x`. -/
def normSq (G : RatMatrix n) (x : Fin n → ℚ) : ℚ := x ⬝ᵥ G *ᵥ x

/-- `G` is the Gram matrix of linearly independent vectors. -/
abbrev IsGram (G : RatMatrix n) : Prop := G.PosDef

/-- The first `k` rows of `G`, followed by those of the identity matrix. -/
def leading (G : RatMatrix n) (k : ℕ) : RatMatrix n :=
  .of fun i j => if i.val < k then G i j else if i = j then 1 else 0

/-- The squared determinant of the lattice that the first `k` basis vectors generate. -/
def minor (G : RatMatrix n) (k : ℕ) : ℚ := (leading G k).det

/-- Row `k` holds the coordinates of the Gram–Schmidt vector number `k`. -/
def orthogonal (G : RatMatrix n) : RatMatrix n := .of fun k i => (leading G k)⁻¹ i k

/-- The squared Gram–Schmidt lengths. -/
def sqLength (G : RatMatrix n) (k : Fin n) : ℚ := (G *ᵥ orthogonal G k) k

/-- Row `i` expresses basis vector number `i` by the Gram–Schmidt vectors. -/
def coefficients (G : RatMatrix n) : RatMatrix n := (orthogonal G)⁻¹

variable {G : RatMatrix n} {x : Fin n → ℚ} {i k : Fin n}

theorem leading_mulVec (k : ℕ) (x : Fin n → ℚ) (i : Fin n) :
    (leading G k *ᵥ x) i = if i.val < k then (G *ᵥ x) i else x i := by
  by_cases h : i.val < k <;> simp [leading, mulVec, dotProduct, h]

theorem conj_apply (A : RatMatrix n) (i j : Fin n) : (A * G * Aᵀ) i j = A i ⬝ᵥ G *ᵥ A j := by
  rw [Matrix.mul_assoc]
  rfl

theorem normSq_conj (A : RatMatrix n) (x : Fin n → ℚ) : normSq (A * G * Aᵀ) x = normSq G (x ᵥ* A) := by
  rw [normSq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, normSq]

namespace IsGram
variable (hG : IsGram G)
include hG

theorem symm : Gᵀ = G := hG.isHermitian

theorem pos (x : Fin n → ℚ) (ne : x ≠ 0) : 0 < normSq G x := hG.dotProduct_mulVec_pos ne

theorem minor_ne_zero (k : ℕ) : minor G k ≠ 0 := fun zero => by
  obtain ⟨x, ne, kernel⟩ := exists_mulVec_eq_zero_iff.2 zero
  refine (hG.pos x ne).ne' (sum_eq_zero (s := univ) (f := fun i => x i * (G *ᵥ x) i) fun i _ => ?_)
  have h := (leading_mulVec k x i).symm.trans (congrFun kernel i)
  split_ifs at h
  exacts [mul_eq_zero_of_right _ h, mul_eq_zero_of_left h _]

/-- The linear system that defines a Gram–Schmidt vector. -/
theorem orthogonal_spec (k i : Fin n) :
    (if i.val < k then (G *ᵥ orthogonal G k) i else orthogonal G k i) = if i = k then 1 else 0 :=
  (leading_mulVec k _ i).symm.trans <|
    (congrFun₂ (mul_nonsing_inv (leading G k) (isUnit_iff_ne_zero.2 (hG.minor_ne_zero k))) i k).trans Matrix.one_apply

theorem unitriangular : IsUnitriangular (orthogonal G) := fun k i le => by
  have h := hG.orthogonal_spec k i
  rw [ite_eq_right (by omega)] at h
  exact h.trans (if_congr eq_comm rfl rfl)

/-- A Gram–Schmidt vector is orthogonal to all earlier basis vectors. -/
theorem dot_orthogonal (h : ∀ l, k < l → x l = 0) : x ⬝ᵥ G *ᵥ orthogonal G k = x k * sqLength G k := by
  refine sum_eq_single_of_mem k (mem_univ k) fun l _ ne => ?_
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact mul_eq_zero_of_right _ ((ite_eq_left lt).symm.trans ((hG.orthogonal_spec k l).trans (ite_eq_right ne)))
  · exact mul_eq_zero_of_left (h l lt) _

theorem diagonalizes : orthogonal G * G * (orthogonal G)ᵀ = diagonal (sqLength G) := by
  have upper (i k : Fin n) (le : i ≤ k) : orthogonal G i ⬝ᵥ G *ᵥ orthogonal G k = diagonal (sqLength G) i k := by
    rw [hG.dot_orthogonal fun l lt => (hG.unitriangular i).after l (lt_of_le_of_lt le lt), hG.unitriangular i k le]
    by_cases h : i = k <;> simp [h]
  ext i k
  rw [conj_apply]
  rcases le_or_gt i k with h | h
  · exact upper i k h
  · rw [dotProduct_mulVec, ← mulVec_transpose, hG.symm, dotProduct_comm, upper k i h.le]
    simp [h.ne, h.ne']

theorem normSq_orthogonal (k : Fin n) : normSq G (orthogonal G k) = sqLength G k := by
  rw [normSq, hG.dot_orthogonal (hG.unitriangular k).after, (hG.unitriangular k).self, one_mul]

theorem sqLength_pos (k : Fin n) : 0 < sqLength G k :=
  hG.normSq_orthogonal k ▸ hG.pos _ fun h => one_ne_zero ((hG.unitriangular k).self.symm.trans (congrFun h k))

/-- Pythagoras' theorem in the Gram–Schmidt basis. -/
theorem normSq_eq (x : Fin n → ℚ) : normSq G x = ∑ k, (x ᵥ* coefficients G) k ^ 2 * sqLength G k := by
  have h := normSq_conj (G := G) (orthogonal G) (x ᵥ* coefficients G)
  rw [hG.diagonalizes, vecMul_vecMul, coefficients, hG.unitriangular.inv_mul, vecMul_one] at h
  rw [← h, normSq, dotProduct]
  refine sum_congr rfl fun k _ => ?_
  rw [mulVec_diagonal, coefficients]
  ring

/-- No combination of earlier vectors shortens a basis vector more than orthogonalization does. -/
theorem sqLength_le (h : EndsAt x k) : sqLength G k ≤ normSq G x := by
  rw [hG.normSq_eq]
  refine le_trans ?_ (single_le_sum (fun l _ => mul_nonneg (sq_nonneg _) (hG.sqLength_pos l).le) (mem_univ k))
  rw [coefficients, (hG.unitriangular.inv.endsAt_vecMul h).self, one_pow, one_mul]

theorem sqLength_first (first : k.val = 0) : sqLength G k = G k k :=
  (sum_eq_single_of_mem k (mem_univ k) fun l _ ne =>
    mul_eq_zero_of_right _ ((hG.unitriangular k).after l (by omega))).trans (by rw [(hG.unitriangular k).self, mul_one])

theorem minor_succ (k : Fin n) : minor G (k + 1) = minor G k * sqLength G k := by
  have update : leading G (k + 1) = (leading G k).updateRow k (G k) := by
    ext i j
    simp only [leading, updateRow_apply, of_apply]
    grind
  rw [minor, update, det_updateRow_eq_sum, sqLength, mulVec, dotProduct, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [orthogonal, of_apply, inv_eq_inv_det_smul_adjugate, Matrix.smul_apply, smul_eq_mul, mul_left_comm, ← minor,
    mul_inv_cancel_left₀ (hG.minor_ne_zero k)]

end IsGram

theorem minor_zero (G : RatMatrix n) : minor G 0 = 1 := by
  rw [minor, show leading G 0 = 1 from Matrix.ext fun i j => by simp [leading, Matrix.one_apply], det_one]

theorem IsGram.minor_pos (hG : IsGram G) : ∀ k ≤ n, 0 < minor G k
  | 0, _ => by simp [minor_zero]
  | k + 1, le => hG.minor_succ ⟨k, le⟩ ▸ mul_pos (hG.minor_pos k (by omega)) (hG.sqLength_pos _)

theorem IsGram.minor_le {H : RatMatrix n} (hG : IsGram G) (hH : IsGram H) (h : ∀ k, sqLength G k ≤ sqLength H k) :
    ∀ k ≤ n, minor G k ≤ minor H k
  | 0, _ => by simp [minor_zero]
  | k + 1, le => by
    rw [hG.minor_succ ⟨k, le⟩, hH.minor_succ ⟨k, le⟩]
    exact mul_le_mul (hG.minor_le hH h k (by omega)) (h _) (hG.sqLength_pos _).le (hH.minor_pos k (by omega)).le

/-! ## Changing the basis -/

/-- The Gram matrix of the vectors whose coordinates are the rows of `U`. -/
def rebase (G : RatMatrix n) (U : Matrix (Fin n) (Fin n) ℤ) : RatMatrix n :=
  .of fun i j => ofInt (U i) ⬝ᵥ G *ᵥ ofInt (U j)

/-- An integer matrix as a rational one. -/
def toRat (U : Matrix (Fin n) (Fin n) ℤ) : RatMatrix n := U.map (↑)

variable {T U : Matrix (Fin n) (Fin n) ℤ}

theorem toRat_mul : toRat (T * U) = toRat T * toRat U := Matrix.map_mul (f := Int.castRingHom ℚ)

theorem toRat_one : toRat (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem det_toRat (U : Matrix (Fin n) (Fin n) ℤ) : (toRat U).det = U.det := (Int.cast_det U).symm

theorem rebase_eq : rebase G U = toRat U * G * (toRat U)ᵀ := Matrix.ext fun i j => (conj_apply (toRat U) i j).symm

theorem rebase_one : rebase G 1 = G := by simp [rebase_eq, toRat_one]

theorem rebase_mul : rebase G (T * U) = rebase (rebase G U) T := by
  simp only [rebase_eq, toRat_mul, transpose_mul, Matrix.mul_assoc]

theorem IsGram.rebase (hG : IsGram G) (hU : IsUnit U.det) : IsGram (rebase G U) := by
  have unit : IsUnit (toRat U) := ((isUnit_iff_isUnit_det U).2 hU).map (Int.castRingHom ℚ).mapMatrix
  rw [rebase_eq]
  exact hG.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit unit)

end LatticeGap.LLL
