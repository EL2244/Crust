import LatticeGap.Simulation.Query
import LatticeGap.Problems.Basic
/-!
# The normal form of an instance (Section 9.1)

We scale the instance so that `d = 1`, bring the rank up to `n` with long vectors along new axes, and project the target
onto the span. The basis is not reduced here, since the Gaussian sampler does that itself.
-/
noncomputable section
namespace LatticeGap
open Complexity Finset Matrix

/-! ## Coordinates with respect to rational vectors -/

section
variable {n : ℕ} {ι : Type} [Fintype ι] (V : Matrix (Fin n) ι ℚ)
  (independent : ∀ z : Fin n → ℝ, z ᵥ* V.map (↑) = 0 → z = 0)

private theorem quad_rows (z : Fin n → ℝ) :
    quad (.of fun a b => ((∑ j, V a j * V b j : ℚ) : ℝ)) z = z ᵥ* V.map (↑) ⬝ᵥ z ᵥ* V.map (↑) := by
  rw [show (of fun a b => ((∑ j, V a j * V b j : ℚ) : ℝ)) = V.map ((↑) : ℚ → ℝ) * (V.map ((↑) : ℚ → ℝ))ᵀ from
    Matrix.ext fun a b => by simp [Matrix.mul_apply], quad, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

/-- The Gram matrix of the rows of `V`. -/
def Gram.ofRows : Gram n where
  entry a b := ⟨∑ j, V a j * V b j⟩
  isPosDef := .of_dotProduct_mulVec_pos (Matrix.ext fun a b => by simp [mul_comm]) fun z hz =>
    (dotProduct_star_self_pos_iff.2 (mt (independent z) hz)).trans_eq (quad_rows V z).symm

theorem quad_ofRows (z : Fin n → ℝ) : quad (Gram.ofRows V independent).real z = z ᵥ* V.map (↑) ⬝ᵥ z ᵥ* V.map (↑) :=
  quad_rows V z

/-- The coordinates of the projection of `T` onto the span of the rows. -/
def projection (T : ι → ℚ) (a : Fin n) : Binary ℚ := ⟨∑ b, (Gram.ofRows V independent).rat⁻¹ a b * ∑ j, V b j * T j⟩

/-- The projection is at least as close to each lattice point as the target is. -/
theorem quad_offset_projection_le (T : ι → ℚ) (y : Fin n → ℤ) :
    quad (Gram.ofRows V independent).real (offset (projection V independent T) y) ≤
      ((fun j => (T j : ℝ)) - ofInt y ᵥ* V.map (↑)) ⬝ᵥ ((fun j => (T j : ℝ)) - ofInt y ᵥ* V.map (↑)) := by
  set G := Gram.ofRows V independent
  let W : Matrix (Fin n) ι ℝ := V.map (↑)
  let p (a : Fin n) : ℝ := (projection V independent T a).val
  have solves : V *ᵥ (Vᵀ *ᵥ (G.rat⁻¹ *ᵥ (V *ᵥ T))) = V *ᵥ T := by
    rw [mulVec_mulVec _ V, mulVec_mulVec _ _ G.rat⁻¹, show V * Vᵀ = G.rat from rfl, mul_nonsing_inv _ G.isUnit_det_rat,
      one_mulVec]
  have normal : W *ᵥ ((fun j => (T j : ℝ)) - p ᵥ* W) = 0 := by
    rw [mulVec_sub, sub_eq_zero, ← mulVec_transpose]
    ext a
    simpa [mulVec, dotProduct, W, p, projection] using congrArg (fun v => (v a : ℝ)) solves.symm
  have split : (fun j => (T j : ℝ)) - ofInt y ᵥ* W = (p - ofInt y) ᵥ* W + ((fun j => (T j : ℝ)) - p ᵥ* W) := by
    rw [sub_vecMul]
    abel
  rw [quad_ofRows, split, show offset (projection V independent T) y = p - ofInt y from rfl]
  generalize (fun j => (T j : ℝ)) - p ᵥ* W = rest at normal
  have orthogonal : (p - ofInt y) ᵥ* W ⬝ᵥ rest = 0 := by rw [← dotProduct_mulVec, normal, dotProduct_zero]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm rest (_ ᵥ* _), orthogonal, add_zero, zero_add]
  exact le_add_of_nonneg_right (dotProduct_star_self_nonneg rest)

end

/-! ## Padding -/

/-- A vector cut off, or filled up with zeros, to another length. -/
def resize {R : Type} [Zero R] {m : ℕ} (m' : ℕ) (z : Fin m → R) (i : Fin m') : R :=
  if h : i.val < m then z ⟨i, h⟩ else 0

private theorem resize_eq_sum {m m' : ℕ} (z : Fin m → ℝ) (i : Fin m') :
    resize m' z i = ∑ a : Fin m, if a.val = i.val then z a else 0 := by
  rw [resize]
  split_ifs with h
  · rw [sum_eq_single ⟨i, h⟩ (fun a _ ne => ite_eq_right fun eq => ne (Fin.ext eq)) (by simp), ite_eq_left rfl]
  · exact (sum_eq_zero fun a _ => ite_eq_right (by omega)).symm

private theorem sum_mul_resize {m m' : ℕ} (z : Fin m → ℝ) (u : Fin m' → ℝ) :
    ∑ a, z a * resize m u a = ∑ i, resize m' z i * u i := by
  simp only [resize_eq_sum, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  exact sum_comm.trans (by simp only [eq_comm])

variable (n : ℕ) (t : Target) (d : ℚ)

/-- The unit of length. It is `d`, unless the instance is not a proper one. -/
def lengthUnit : ℚ := if 0 < d then d else 1

theorem lengthUnit_pos : (0 : ℝ) < lengthUnit d := by unfold lengthUnit; split_ifs <;> simp [*]

/-- The scaled basis, followed by vectors of length `3n` along new axes. -/
def paddedBasis : Matrix (Fin n) (Fin t.basis.dim ⊕ Fin n) ℚ := .of fun a j =>
  match j with
  | .inl j => resize n (fun i => ((t.basis.vector i j).val : ℚ)) a / lengthUnit d
  | .inr b => if a = b ∧ t.basis.rank ≤ b.val then 3 * n else 0

variable {n}

theorem vecMul_paddedBasis_inl (z : Fin n → ℝ) (j : Fin t.basis.dim) : (z ᵥ* (paddedBasis n t d).map (↑)) (.inl j) =
    (∑ i, resize t.basis.rank z i * (t.basis.vector i j).val) / lengthUnit d := by
  rw [← sum_mul_resize, sum_div, vecMul, dotProduct]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : a.val < t.basis.rank <;> simp [paddedBasis, resize, h, mul_div_assoc]

theorem vecMul_paddedBasis_inr (z : Fin n → ℝ) (b : Fin n) :
    (z ᵥ* (paddedBasis n t d).map (↑)) (.inr b) = if t.basis.rank ≤ b.val then z b * (3 * n) else 0 := by
  by_cases h : t.basis.rank ≤ b.val <;> simp [vecMul, dotProduct, paddedBasis, h, apply_ite]

theorem paddedBasis_independent (z : Fin n → ℝ) (h : z ᵥ* (paddedBasis n t d).map (↑) = 0) : z = 0 := funext fun a => by
  by_cases old : a.val < t.basis.rank
  · have := Fintype.linearIndependent_iff.1 t.basis.independent (resize t.basis.rank z) (PiLp.ext fun j => by
      simpa [vecMul_paddedBasis_inl, (Rat.cast_pos.1 (lengthUnit_pos d)).ne'] using congrFun h (.inl j))
    simpa [resize] using this ⟨a, old⟩
  · simpa [vecMul_paddedBasis_inr, not_lt.1 old, a.pos.ne'] using congrFun h (.inr a)

variable (n)

/-- The Gram matrix of the normal form. -/
def normalGram : Gram n := .ofRows (paddedBasis n t d) (paddedBasis_independent t d)

/-- The target of the normal form. -/
def normalTarget : Fin n → Binary ℚ := projection (paddedBasis n t d) (paddedBasis_independent t d) fun j =>
  match j with
  | .inl j => (t.point j).val / lengthUnit d
  | .inr _ => 0

variable {n t d}

private theorem sum_div_mul_div {N : ℕ} (v : Space N) (d : ℝ) : ∑ j, v j / d * (v j / d) = (‖v‖ / d) ^ 2 := by
  simp only [← sq, div_pow, ← sum_div, EuclideanSpace.real_norm_sq_eq]

/-- The normal form of an instance of `BDD` is normalized, and its solution gives the closest point. -/
theorem Target.IsBDD.normalize (h : t.IsBDD d n (gap n)) (hn : 1 ≤ n) :
    ∃ y, IsNormalized (normalGram n t d) (normalTarget n t d) y ∧
      t.IsClosest (t.basis.point (resize t.basis.rank y)) := by
  obtain ⟨rank, pos, ⟨_, mem, near⟩, sparse⟩ := h
  obtain ⟨y, rfl⟩ := IntBasis.mem_lattice.1 mem
  have hd : (0 : ℝ) < d := mod_cast pos
  have unit : lengthUnit d = d := ite_eq_left pos
  have three := three_le_gap hn
  have old (z : Fin n → ℤ) (j) : (ofInt z ᵥ* (paddedBasis n t d).map ((↑) : ℚ → ℝ)) (.inl j) =
      toReal (t.basis.point (resize t.basis.rank z)) j / d := by
    simp [vecMul_paddedBasis_inl, unit, toReal, IntBasis.point, resize, apply_dite]
  have back : resize t.basis.rank (resize n y) = y := funext fun i => by simp [resize, i.2.trans_le rank]
  refine ⟨resize n y, ⟨fun z hz => ?_, (quad_offset_projection_le _ _ _ _).trans ?_⟩, ?_⟩
  · have nonzero : ofInt z ᵥ* (paddedBasis n t d).map ((↑) : ℚ → ℝ) ≠ 0 := fun zero =>
      hz (funext fun a => by simpa using congrFun (paddedBasis_independent t d _ zero) a)
    rw [normalGram, quad_ofRows, dotProduct]
    obtain ⟨j | b, hj⟩ := Function.ne_iff.1 nonzero
    · -- The vector has a nonzero part in the old lattice.
      have long := minDist_le (t.basis.point_mem (resize t.basis.rank z)) fun zero => hj (by simp [old, zero])
      simp only [Fintype.sum_sum_type, old, sum_div_mul_div]
      exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by linarith) ((le_div_iff₀ hd).2 (sparse.trans long)) 2)
        (sum_nonneg fun _ _ => mul_self_nonneg _)
    · -- It has a nonzero part along a new axis.
      obtain ⟨new, ne, -⟩ : t.basis.rank ≤ b.val ∧ z b ≠ 0 ∧ n ≠ 0 := by simpa [vecMul_paddedBasis_inr] using hj
      have one : (1 : ℝ) ≤ (z b : ℝ) ^ 2 := mod_cast Int.add_one_le_of_lt (by positivity : 0 < z b ^ 2)
      refine le_trans ?_ (single_le_sum (fun _ _ => mul_self_nonneg _) (mem_univ (Sum.inr b)))
      rw [vecMul_paddedBasis_inr, ite_eq_left new, ← sq, mul_pow]
      exact (pow_le_pow_left₀ (by linarith) (gap_le hn) 2).trans (le_mul_of_one_le_left (sq_nonneg _) one)
  · have new (b) : (ofInt (resize n y) ᵥ* (paddedBasis n t d).map ((↑) : ℚ → ℝ)) (.inr b) = 0 := by
      rw [vecMul_paddedBasis_inr]
      split_ifs with h
      exacts [by simp [resize, not_lt.2 h], rfl]
    simp only [dotProduct, Fintype.sum_sum_type, Pi.sub_apply, old, new, back, unit, Rat.cast_div, ← sub_div,
      Rat.cast_zero, sub_zero, mul_zero, sum_const_zero, add_zero]
    exact (sum_div_mul_div (t.position - toReal (t.basis.point y)) d).trans_le
      (pow_le_one₀ (by positivity) ((div_le_one hd).2 ((dist_eq_norm _ _).ge.trans near)))
  · rw [back]
    exact Target.isClosest_of_le mem (by linarith [mul_le_mul_of_nonneg_right three hd.le])

end LatticeGap
