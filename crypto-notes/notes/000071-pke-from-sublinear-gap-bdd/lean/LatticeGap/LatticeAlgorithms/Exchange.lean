import LatticeGap.LatticeAlgorithms.GramSchmidt
/-!
# One step of the LLL algorithm

If a Gram–Schmidt vector is much shorter than the one before it, then size reduction followed by an exchange of the two
basis vectors shrinks one of the minors by a constant factor, and enlarges none.
-/
noncomputable section
namespace LatticeGap.LLL
open Matrix Finset

variable {n : ℕ} {G : RatMatrix n} {i j : Fin n}

/-! ## Size reduction -/

/-- Subtracts from each basis vector the nearest combination of the earlier ones. -/
def sizeReduce (G : RatMatrix n) : Matrix (Fin n) (Fin n) ℤ :=
  .of fun i k => nearestPlane (coefficients G)ᵀ (fun l => 1 / 2 - if i = l then 1 else 0) k

/-- The size-reduced basis, expressed by the Gram–Schmidt vectors. -/
def reducedCoefficients (G : RatMatrix n) : RatMatrix n := toRat (sizeReduce G) * coefficients G

namespace IsGram
variable (hG : IsGram G)
include hG

theorem abs_reducedCoefficients (i l : Fin n) : |reducedCoefficients G i l - if i = l then 1 else 0| ≤ 1 / 2 := by
  have triangular := hG.unitriangular.inv
  have h := floor_nearestPlane (A := (coefficients G)ᵀ) Fin.rev (fun k => (triangular k).self)
    (fun k l ne le => (triangular l).after k (lt_of_le_of_ne (Fin.rev_le_rev.1 le) ne))
    (fun l => 1 / 2 - if i = l then 1 else 0) l
  rw [mulVec_transpose] at h
  change ⌊reducedCoefficients G i l + _⌋ = 0 at h
  rw [Int.floor_eq_iff, Int.cast_zero] at h
  exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

theorem unitriangular_sizeReduce : IsUnitriangular (toRat (sizeReduce G)) := fun i =>
  hG.unitriangular.inv.endsAt_of fun l _ (eq : reducedCoefficients G i l = sizeReduce G i l) => by
    have near : |((sizeReduce G i l - if i = l then 1 else 0 : ℤ) : ℚ)| < 1 := by
      push_cast
      linarith [eq ▸ hG.abs_reducedCoefficients i l]
    have same := sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast near))
    simp [toRat, same]

theorem unitriangular_reducedCoefficients : IsUnitriangular (reducedCoefficients G) :=
  hG.unitriangular_sizeReduce.mul hG.unitriangular.inv

theorem det_sizeReduce : (sizeReduce G).det = 1 := by
  exact_mod_cast (det_toRat _).symm.trans hG.unitriangular_sizeReduce.det

theorem sizeReduced : IsGram (LLL.rebase G (sizeReduce G)) := hG.rebase (hG.det_sizeReduce ▸ isUnit_one)

theorem normSq_sizeReduced (x : Fin n → ℚ) :
    normSq (LLL.rebase G (sizeReduce G)) x = ∑ k, (x ᵥ* reducedCoefficients G) k ^ 2 * sqLength G k := by
  rw [rebase_eq, normSq_conj, hG.normSq_eq, vecMul_vecMul, reducedCoefficients]

theorem minor_sizeReduced_le : ∀ k ≤ n, minor (LLL.rebase G (sizeReduce G)) k ≤ minor G k :=
  hG.sizeReduced.minor_le hG fun k =>
    (hG.sizeReduced.sqLength_le (hG.unitriangular_reducedCoefficients.inv k)).trans_eq <| by
      simp [hG.normSq_sizeReduced, hG.unitriangular_reducedCoefficients.inv_vecMul]

/-- The vectors of a size-reduced basis are not much longer than the Gram–Schmidt vectors. -/
theorem normSq_sizeReduce_le (i : Fin n) : normSq G (ofInt (sizeReduce G i)) ≤ ∑ k, 2 ^ 2 * sqLength G k := by
  rw [hG.normSq_eq]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (hG.sqLength_pos k).le
  have h := abs_le.1 (hG.abs_reducedCoefficients i k)
  change reducedCoefficients G i k ^ 2 ≤ _
  split_ifs at h <;> exact sq_le_sq' (by linarith [h.1]) (by linarith [h.2])

end IsGram

/-! ## The exchange -/

/-- The neighbours `i` and `j` are in the wrong order. -/
def IsDescent (G : RatMatrix n) (i j : Fin n) : Prop := j.val = i.val + 1 ∧ sqLength G j < 2 / 3 * sqLength G i

instance : Decidable (IsDescent G i j) := inferInstanceAs (Decidable (_ ∧ _))

/-- Size reduction, and then an exchange of two basis vectors. -/
def exchange (G : RatMatrix n) (i j : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  .of fun k l => sizeReduce G (Equiv.swap i j k) l

theorem rebase_exchange :
    rebase G (exchange G i j) = (rebase G (sizeReduce G)).submatrix (Equiv.swap i j) (Equiv.swap i j) := rfl

theorem normSq_submatrix (σ : Equiv.Perm (Fin n)) (x : Fin n → ℚ) :
    normSq (G.submatrix σ σ) (fun k => x (σ k)) = normSq G x := by
  simp only [normSq, dotProduct, mulVec, submatrix_apply]
  refine Fintype.sum_equiv σ _ _ fun k => ?_
  rw [Equiv.sum_comp σ fun l => G (σ k) l * x l]

theorem minor_submatrix (σ : Equiv.Perm (Fin n)) {k : ℕ} (h : ∀ i, (σ i).val < k ↔ i.val < k) :
    minor (G.submatrix σ σ) k = minor G k := by
  unfold minor
  rw [← det_submatrix_equiv_self σ (leading G k)]
  exact congrArg det (Matrix.ext fun i j => by simp [leading, h])

namespace IsGram
variable (hG : IsGram G)
include hG

theorem isUnit_det_exchange (i j : Fin n) : IsUnit (exchange G i j).det := by
  rw [show exchange G i j = (sizeReduce G).submatrix (Equiv.swap i j) id from rfl, det_permute, hG.det_sizeReduce,
    mul_one]
  exact Units.isUnit _

theorem minor_exchange_le_of_ne (next : j.val = i.val + 1) {k : ℕ} (le : k ≤ n) (ne : k ≠ j) :
    minor (LLL.rebase G (exchange G i j)) k ≤ minor G k := by
  rw [rebase_exchange, minor_submatrix _ fun l => by rw [Equiv.swap_apply_def]; split_ifs <;> omega]
  exact hG.minor_sizeReduced_le k le

/-- The vector that moves forward keeps at most half of its predecessor's Gram–Schmidt vector. -/
theorem sqLength_exchange_le (next : j.val = i.val + 1) :
    sqLength (LLL.rebase G (exchange G i j)) i ≤ sqLength G j + sqLength G i / 4 := by
  have hμ := hG.unitriangular_reducedCoefficients
  have ne : j ≠ i := by omega
  have half := abs_le.1 (hG.abs_reducedCoefficients j i)
  rw [ite_eq_right ne, sub_zero] at half
  have norm := hG.normSq_sizeReduced
  generalize reducedCoefficients G = μ at hμ half norm
  have entry : μ⁻¹ j i = -μ j i := by
    have h := hμ.vecMul_last (x := μ⁻¹ j - (1 : RatMatrix n) j) (k := i) fun l lt => by
      simp [hμ.inv j l (by omega), Matrix.one_apply]
    rw [sub_vecMul, Pi.sub_apply, hμ.inv_vecMul] at h
    simpa [ne, vecMul, dotProduct, Matrix.one_apply] using h.symm
  let x := μ⁻¹ j + μ j i • μ⁻¹ i
  have ends : EndsAt (fun l => x (Equiv.swap i j l)) i := fun l le => by
    obtain rfl | rfl | lt : l = i ∨ l = j ∨ j < l := by omega
    · simp [x, (hμ.inv j).self, (hμ.inv l).after j (by omega)]
    · simp [x, (hμ.inv i).self, entry, ne.symm]
    · have lt' : i < l := by omega
      simp [x, Equiv.swap_apply_of_ne_of_ne lt'.ne' lt.ne', (hμ.inv j).after l lt, (hμ.inv i).after l lt', lt'.ne]
  have square (k : Fin n) : (x ᵥ* μ) k ^ 2 = (if j = k then 1 else 0) + if i = k then μ j i ^ 2 else 0 := by
    simp only [x, add_vecMul, smul_vecMul, Pi.add_apply, Pi.smul_apply, hμ.inv_vecMul, smul_eq_mul]
    split_ifs <;> first | omega | ring
  refine ((hG.rebase (hG.isUnit_det_exchange i j)).sqLength_le ends).trans ?_
  rw [rebase_exchange, normSq_submatrix, norm]
  simp only [square, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  linarith [mul_le_mul_of_nonneg_right (sq_le_sq' half.1 half.2) (hG.sqLength_pos i).le]

theorem minor_exchange_lt (h : IsDescent G i j) : minor (LLL.rebase G (exchange G i j)) j ≤ 11 / 12 * minor G j := by
  have new := hG.rebase (hG.isUnit_det_exchange i j)
  rw [h.1, hG.minor_succ, new.minor_succ, mul_left_comm]
  exact mul_le_mul (hG.minor_exchange_le_of_ne h.1 i.2.le (by have := h.1; omega))
    (by linarith [hG.sqLength_exchange_le h.1, h.2]) (new.sqLength_pos i).le (hG.minor_pos i i.2.le).le

theorem minor_exchange_le (h : IsDescent G i j) {k : ℕ} (le : k ≤ n) :
    minor (LLL.rebase G (exchange G i j)) k ≤ minor G k := by
  obtain rfl | ne := eq_or_ne k j
  · linarith [hG.minor_exchange_lt h, hG.minor_pos j le]
  · exact hG.minor_exchange_le_of_ne h.1 le ne

end IsGram
end LatticeGap.LLL
