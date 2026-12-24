import LatticeGap.LatticeAlgorithms.Time
/-!
# Dual vectors in the Gram–Schmidt frame

Describe a dual vector by its inner products with the Gram–Schmidt vectors of a basis. In these coordinates the Gaussian
is a product, and every unit cell contains a point of any given coset of the dual lattice, which the nearest-plane
algorithm finds.
-/
noncomputable section
namespace LatticeGap.LLL
open Complexity Matrix Finset Real

variable {n : ℕ} {G : RatMatrix n} {U : Matrix (Fin n) (Fin n) ℤ}

/-- The Gram–Schmidt vectors of the basis `U`, in the original coordinates. -/
def frame (G : RatMatrix n) (U : Matrix (Fin n) (Fin n) ℤ) : RatMatrix n := orthogonal (rebase G U) * toRat U

/-- The integer vector `u` for which `u + c` lies in the cell `r`. -/
def cellPoint (G : RatMatrix n) (U : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℚ) (r : Fin n → ℤ) (i : Fin n) : ℤ :=
  ⌊((toRat U)⁻¹ *ᵥ ofInt (nearestPlane (orthogonal (rebase G U)) fun j =>
    (orthogonal (rebase G U) *ᵥ toRat U *ᵥ c) j - r j)) i⌋

theorem mulVec_floor_inv (hU : IsUnit U.det) (z : Fin n → ℤ) :
    toRat U *ᵥ (ofInt fun i => ⌊((toRat U)⁻¹ *ᵥ ofInt z) i⌋) = ofInt z := by
  have inverse : toRat U * toRat U⁻¹ = 1 := by rw [← toRat_mul, mul_nonsing_inv U hU, toRat_one]
  have integral : toRat U⁻¹ *ᵥ ofInt z = ofInt (U⁻¹ *ᵥ z) := funext fun i => by simp [toRat, mulVec, dotProduct]
  simp only [inv_eq_right_inv inverse, integral, ofInt_apply, Int.floor_intCast]
  rw [← integral, mulVec_mulVec, inverse, one_mulVec]

theorem floor_cellPoint (hG : IsGram G) (hU : IsUnit U.det) (c : Fin n → ℚ) (r : Fin n → ℤ) (j : Fin n) :
    ⌊(frame G U *ᵥ (ofInt (cellPoint G U c r) + c)) j⌋ = r j := by
  have triangular := (hG.rebase hU).unitriangular
  have h := floor_nearestPlane id (fun k => (triangular k).self)
    (fun k l ne le => (triangular k).after l (lt_of_le_of_ne le ne.symm))
    (fun j => (orthogonal (rebase G U) *ᵥ toRat U *ᵥ c) j - r j) j
  rw [← add_sub_assoc, Int.floor_sub_intCast, sub_eq_zero] at h
  unfold cellPoint
  rwa [frame, ← mulVec_mulVec, mulVec_add, mulVec_floor_inv hU, mulVec_add]

/-- In an orthogonal frame of volume 1, the Gaussian density is a product. -/
theorem density_eq_prod {S W : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} (pos : ∀ j, 0 < w j)
    (volume : W.det * W.det = 1) (diag : W * S * Wᵀ = diagonal fun j => w j ^ 2) (v : Fin n → ℝ) :
    density S v = ∏ j, exp (-π * ((W *ᵥ v) j ^ 2 / w j ^ 2)) / w j := by
  have inverse : S⁻¹ = Wᵀ * ((diagonal fun j => (w j ^ 2)⁻¹) * W) := inv_eq_left_inv <| by
    rw [Matrix.mul_assoc, mul_eq_one_comm, Matrix.mul_assoc _ W, Matrix.mul_assoc, diag, diagonal_mul_diagonal]
    simp [(pos _).ne']
  have determinant : S.det = (∏ j, w j) ^ 2 := by
    rw [← prod_pow, ← det_diagonal, ← diag, det_mul, det_mul, det_transpose, mul_right_comm, volume, one_mul]
  rw [density, determinant, sqrt_sq (prod_nonneg fun j _ => (pos j).le), prod_div_distrib, ← exp_sum, ← Finset.mul_sum,
    weight, quad, inverse, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, dotProduct]
  congr 3
  exact sum_congr rfl fun j _ => by rw [mulVec_diagonal]; ring

theorem density_frame (hG : IsGram G) (hU : IsUnit U.det) {s : ℝ} (hs : 0 < s) (v : Fin n → ℚ) :
    density (s ^ 2 • G.map ((↑) : ℚ → ℝ)) (fun i => v i) =
      ∏ j, exp (-π * (((frame G U *ᵥ v) j : ℝ) ^ 2 / (s * √(sqLength (rebase G U) j : ℝ)) ^ 2)) /
        (s * √(sqLength (rebase G U) j : ℝ)) := by
  have hR := hG.rebase hU
  have pos (j : Fin n) : (0 : ℝ) < sqLength (rebase G U) j := by exact_mod_cast hR.sqLength_pos j
  have diag : frame G U * G * (frame G U)ᵀ = diagonal (sqLength (rebase G U)) := by
    rw [← hR.diagonalizes, frame]
    generalize orthogonal (rebase G U) = ν
    simp only [rebase_eq, transpose_mul, Matrix.mul_assoc]
  have volume : (frame G U).det * (frame G U).det = 1 := by
    rw [frame, det_mul, hR.unitriangular.det, one_mul, det_toRat]
    rcases Int.isUnit_iff.1 hU with h | h <;> simp [h]
  generalize frame G U = W, sqLength (rebase G U) = d at *
  rw [density_eq_prod (W := W.map (↑)) (w := fun j => s * √(d j : ℝ)) fun j => mul_pos hs (sqrt_pos.2 (pos j))]
  · simp [mulVec, dotProduct]
  · rw [show (W.map ((↑) : ℚ → ℝ)).det = W.det from ((Rat.castHom ℝ).map_det W).symm]
    exact_mod_cast volume
  · ext i j
    have entry : (W.map ((↑) : ℚ → ℝ) * G.map ((↑) : ℚ → ℝ) * (W.map ((↑) : ℚ → ℝ))ᵀ) i j = (W * G * Wᵀ) i j := by
      simp [Matrix.mul_apply]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, entry, diag]
    by_cases h : i = j <;> simp [h, mul_pow, sq_sqrt (pos _).le]

@[scoped ptime] theorem btime_cellPoint {α : Type} {e : α → Tree} {n : α → ℕ} {G : ∀ a, RatMatrix (n a)}
    {U : ∀ a, Matrix (Fin (n a)) (Fin (n a)) ℤ} {c : ∀ a, Fin (n a) → ℚ} {r : ∀ a, Fin (n a) → ℤ} {i : ∀ a, Fin (n a)}
    (hn : PTime e n) (hG : BTime (ext (ext e fun a => Fin (n a)) fun p => Fin (n p.1)) fun p => G p.1.1 p.1.2 p.2)
    (hU : BTime (ext (ext e fun a => Fin (n a)) fun p => Fin (n p.1)) fun p => U p.1.1 p.1.2 p.2)
    (hc : BTime (ext e fun a => Fin (n a)) fun p => c p.1 p.2)
    (hr : BTime (ext e fun a => Fin (n a)) fun p => r p.1 p.2) (hi : PTime e i) :
    BTime e fun a => cellPoint (G a) (U a) (c a) (r a) (i a) := by
  polytime [btime_inv]

end LatticeGap.LLL
