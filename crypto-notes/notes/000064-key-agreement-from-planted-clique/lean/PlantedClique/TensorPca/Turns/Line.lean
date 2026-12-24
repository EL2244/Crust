import PlantedClique.TensorPca.Turns.Backward

/-!
# The last line

Projecting onto the last line keeps the inner product of the two vectors. If Alice's vector has a uniform direction,
then the line is symmetric under the rotations that fix Bob's. So, apart from its component along Bob's vector, it is
nearly orthogonal to any fixed vector.
-/

noncomputable section

namespace PlantedClique.Pca

open Finset Matrix MeasureTheory

variable {n t : ℕ} {x y : Vec n t} {F : Matrix (Fin (n ^ t)) (Fin (n ^ (t + 1))) ℝ}

/-! ## The inner product is kept -/

/-- A projection that fixes one of two vectors keeps their inner product. -/
theorem ae_announce_dotProduct [NeZero n] (x y : Vec n (t + 1)) :
    ∀ᵐ U : Basis n t ∂(announce _ x).toMeasure, (Uᵀ *ᵥ y) ⬝ᵥ Uᵀ *ᵥ x = x ⬝ᵥ y := by
  obtain rfl | nonzero := eq_or_ne x 0
  · exact ae_of_all _ fun U => by simp
  filter_upwards [ae_announce (card_le_card_succ n t) nonzero] with U ⟨_, contains⟩
  rw [adjoint_dotProduct, contains, dotProduct_comm]

/-- **Lemma 14.8,** first sentence. With probability 1, the product of the two last numbers is the inner product of the
two first vectors. -/
theorem ae_turns_product [NeZero n] (x y : Vec n t) :
    ∀ᵐ Us ∂(turns x y).toMeasure, (x ⬝ᵥ Us.line) * (y ⬝ᵥ Us.line) = x ⬝ᵥ y := by
  induction t with
  | zero => exact Random.ae_pure (Bases.dotProduct_line_zero _ x y)
  | succ t ih =>
    rw [turns]
    refine Random.ae_bind ((ae_announce_dotProduct x y).mono fun U kept => Random.ae_map_of ?_)
    filter_upwards [ih (Uᵀ *ᵥ y) (Uᵀ *ᵥ x)] with Us product
    rw [← kept, ← product, Bases.line_cons, adjoint_dotProduct, adjoint_dotProduct, mul_comm]

/-- If the inner product is not zero, then no vector vanishes on the way, and so all bases are orthonormal. -/
theorem ae_turns_orthonormal [NeZero n] (meet : x ⬝ᵥ y ≠ 0) : ∀ᵐ Us ∂(turns x y).toMeasure, Us.Orthonormal := by
  induction t with
  | zero => exact Random.ae_pure trivial
  | succ t ih =>
    have nonzero : x ≠ 0 := fun zero => meet (by simp [zero])
    rw [turns]
    refine Random.ae_bind ?_
    filter_upwards [ae_announce (card_le_card_succ n t) nonzero, ae_announce_dotProduct x y] with U ⟨hU, _⟩ kept
    exact Random.ae_map_of ((ih (kept.trans_ne meet)).mono fun _ later => ⟨hU, later⟩)

/-- The two facts together. -/
theorem ae_turns [NeZero n] (meet : x ⬝ᵥ y ≠ 0) :
    ∀ᵐ Us ∂(turns x y).toMeasure, Us.Orthonormal ∧ (x ⬝ᵥ Us.line) * (y ⬝ᵥ Us.line) = x ⬝ᵥ y :=
  (ae_turns_orthonormal meet).and (ae_turns_product x y)

/-- Alice's vector is almost never orthogonal to Bob's. -/
theorem ae_sphere_projection_meets (hF : F * Fᵀ = 1) (nonzero : y ≠ 0) :
    ∀ᵐ c ∂(sphere _).toMeasure, (F *ᵥ c) ⬝ᵥ y ≠ 0 := by
  rw [← l2Norm_pos, ← l2Norm_isometry_mulVec (V := Fᵀ) hF, l2Norm_pos] at nonzero
  simpa only [adjoint_dotProduct, dotProduct_comm y] using ae_sphere_dotProduct_ne_zero nonzero

/-! ## Symmetry around Bob's vector -/

/-- Rotating both vectors rotates the first basis, and so the last line. -/
theorem turns_map_line_rotation {R : Matrix (Fin (n ^ (t + 1))) (Fin (n ^ (t + 1))) ℝ} (hR : Rᵀ * R = 1)
    (x y : Vec n (t + 1)) : (turns (R *ᵥ x) (R *ᵥ y)).map (·.line) = ((turns x y).map (·.line)).map (R *ᵥ ·) := by
  simp only [turns, announce_rotation hR]
  flatten
  simp only [transpose_mul, ← mulVec_mulVec, transpose_orthonormal_mulVec hR, Bases.line_cons]

/-- The law of `e`, when Alice projects a uniform unit vector by `F` and Bob holds `y`. -/
def lastLine (F : Matrix (Fin (n ^ t)) (Fin (n ^ (t + 1))) ℝ) (y : Vec n t) : Random (Vec n t) :=
  ((sphere _).map (F *ᵥ ·)).bind fun x => (turns x y).map (·.line)

theorem ae_lastLine [NeZero n] (hF : F * Fᵀ = 1) (nonzero : y ≠ 0) : ∀ᵐ e ∂(lastLine F y).toMeasure, l2Norm e = 1 := by
  rw [lastLine, Random.map_bind]
  refine Random.ae_bind ((ae_sphere_projection_meets hF nonzero).mono fun c meet => ?_)
  exact Random.ae_map_of ((ae_turns_orthonormal meet).mono fun Us h => h.l2Norm_line)

/-- No rotation changes the law of Alice's vector. So those that fix Bob's do not change the law of `e`. -/
theorem lastLine_symmetric {F : Matrix (Fin (n ^ (t + 1))) (Fin (n ^ (t + 2))) ℝ} (hF : F * Fᵀ = 1) (y : Vec n (t + 1))
    (R) (hR : Rᵀ * R = 1) (fixes : R *ᵥ y = y) : (lastLine F y).map (R *ᵥ ·) = lastLine F y := by
  have rotated : R * F * (R * F)ᵀ = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F, hF, Matrix.one_mul, mul_eq_one_comm.1 hR]
  calc _ = lastLine (R * F) (R *ᵥ y) := by
        rw [lastLine, lastLine, Random.map_bind, Random.map_bind, Random.bind_map]
        simp only [← mulVec_mulVec, turns_map_line_rotation hR]
    _ = lastLine F y := by rw [fixes, lastLine, spherical_sphere.map_mulVec_congr rotated hF, lastLine]

section

variable {I : Type} [Fintype I] [DecidableEq I] {ν : Random (I → ℝ)} {y : I → ℝ}
  (symmetric : ∀ R : Matrix I I ℝ, Rᵀ * R = 1 → R *ᵥ y = y → ν.map (R *ᵥ ·) = ν)
include symmetric

/-- Let `e` be symmetric around the axis `y`. For the vectors `a` orthogonal to the axis, the mean square of `⟨a, e⟩` is
proportional to `|a|²`, since a reflection takes one such direction to another. -/
theorem ex_sq_proportional {a b : I → ℝ} (ha : a ⬝ᵥ y = 0) (hb : b ⬝ᵥ y = 0) :
    l2Norm b ^ 2 * (ν.ex fun e => (a ⬝ᵥ e) ^ 2) = l2Norm a ^ 2 * ν.ex fun e => (b ⬝ᵥ e) ^ 2 := by
  obtain ⟨R, hR, maps, fixes⟩ := exists_reflection (a := l2Norm b • a) (b := l2Norm a • b)
    (by simp only [l2Norm_smul_of_nonneg (l2Norm_nonneg _), mul_comm])
  have scale (c : ℝ) (a : I → ℝ) : c ^ 2 * (ν.ex fun e => (a ⬝ᵥ e) ^ 2) = ν.ex fun e => ((c • a) ⬝ᵥ e) ^ 2 := by
    simp only [smul_dotProduct, smul_eq_mul, mul_pow, Random.ex_const_mul]
  rw [scale, scale, ← maps]
  conv_lhs => rw [← symmetric R hR (fixes y (by simp [ha, hb]))]
  rw [Random.ex_map]
  simp only [adjoint_dotProduct]

/-- So a unit vector `e` spreads its length evenly over the directions orthogonal to the axis. -/
theorem ex_across_sq_le (hy : l2Norm y = 1) (length : ∀ᵐ e ∂ν.toMeasure, l2Norm e = 1) (v : I → ℝ) :
    (Fintype.card I - 1) * (ν.ex fun e => ((across y *ᵥ v) ⬝ᵥ e) ^ 2) ≤ v ⬝ᵥ v := by
  have projection := isProjection_across hy
  have orthogonal : (across y *ᵥ v) ⬝ᵥ y = 0 := by
    rw [← across_transpose, adjoint_dotProduct, across_mulVec_self hy, dotProduct_zero]
  -- We compare with the rows of the projection. Their squared lengths add up to its rank,
  have rank : ∑ i, l2Norm (across y i) ^ 2 = Fintype.card I - 1 := by
    rw [← frobeniusNorm_sq_eq_sum_rows, projection.frobeniusNorm_sq]
    simp [across, dotProduct_self_of_unit hy]
  -- and the squares of their inner products with `e` add up to at most 1.
  have short : ∀ᵐ e ∂ν.toMeasure, ∑ i, (across y i ⬝ᵥ e) ^ 2 ≤ 1 := length.mono fun e he =>
    (l2Norm_sq_real (across y *ᵥ e)).ge.trans (pow_le_one₀ (l2Norm_nonneg _) (he ▸ projection.l2Norm_mulVec_le e))
  have integrable (i) (hi : i ∈ univ) : Integrable (fun e => (across y i ⬝ᵥ e) ^ 2) ν.toMeasure := by
    refine .of_bound (by fun_prop) 1 (short.mono fun e total => ?_)
    rw [Real.norm_eq_abs, abs_sq]
    exact (single_le_sum (fun j _ => sq_nonneg (across y j ⬝ᵥ e)) hi).trans total
  calc _ = ∑ i, l2Norm (across y i) ^ 2 * ν.ex fun e => ((across y *ᵥ v) ⬝ᵥ e) ^ 2 := by rw [← rank, sum_mul]
    _ = ∑ i, l2Norm (across y *ᵥ v) ^ 2 * ν.ex fun e => (across y i ⬝ᵥ e) ^ 2 :=
        sum_congr rfl fun i _ => ex_sq_proportional symmetric orthogonal (congrFun (across_mulVec_self hy) i)
    _ = l2Norm (across y *ᵥ v) ^ 2 * ν.ex fun e => ∑ i, (across y i ⬝ᵥ e) ^ 2 := by
        simp only [Random.ex, integral_finsetSum _ integrable, mul_sum]
    _ ≤ l2Norm (across y *ᵥ v) ^ 2 * ν.ex fun _ => 1 := mul_le_mul_of_nonneg_left
        (integral_mono_ae (integrable_finsetSum _ integrable) (integrable_const 1) short) (sq_nonneg _)
    _ ≤ v ⬝ᵥ v := by grw [Random.ex_const, mul_one, dotProduct_self_eq_l2Norm_sq, projection.l2Norm_mulVec_le v]

end

/-- Apart from its component along Bob's vector, the last line is nearly orthogonal to any fixed vector `v`. This is the
symmetry that Step 2 of Proposition 14.14 uses, here in mean square only. -/
theorem ex_line_across_sq_le (hn : 2 ≤ n) (hF : F * Fᵀ = 1) (hy : l2Norm y = 1) (v : Vec n t) :
    (((sphere _).bind fun c => turns (F *ᵥ c) y).ex fun Us => (Us.line ⬝ᵥ v - (y ⬝ᵥ Us.line) * (y ⬝ᵥ v)) ^ 2)
      ≤ 2 * (v ⬝ᵥ v) / (n : ℝ) ^ t := by
  obtain _ | t := t
  · -- In dimension 1 there is no other component.
    have nothing (Us : Bases n 0) : (y ⬝ᵥ Us.line) * (y ⬝ᵥ v) = Us.line ⬝ᵥ v := by
      rw [← Us.dotProduct_line_zero y v, ← mul_assoc, Us.dotProduct_line_zero, dotProduct_self_of_unit hy, one_mul,
        dotProduct_comm]
    simp only [nothing, sub_self, Random.ex_const, dotProduct_self_eq_l2Norm_sq]
    simpa using sq_nonneg (l2Norm v)
  have component (e : Vec n (t + 1)) : (across y *ᵥ v) ⬝ᵥ e = e ⬝ᵥ v - (y ⬝ᵥ e) * (y ⬝ᵥ v) := by
    rw [across_mulVec, sub_dotProduct, smul_dotProduct, dotProduct_comm v, smul_eq_mul, mul_comm]
  have : NeZero n := ⟨by omega⟩
  let S : ℝ := (lastLine F y).ex fun e => ((across y *ᵥ v) ⬝ᵥ e) ^ 2
  have nonneg : 0 ≤ S := Random.ex_nonneg _ fun _ => sq_nonneg _
  have spread : ((n : ℝ) ^ (t + 1) - 1) * S ≤ v ⬝ᵥ v := by
    simpa only [Fintype.card_fin, Nat.cast_pow] using
      ex_across_sq_le (lastLine_symmetric hF y) hy (ae_lastLine hF (ne_zero_of_unit hy)) v
  have large : (2 : ℝ) ≤ (n : ℝ) ^ (t + 1) := by exact_mod_cast hn.trans (Nat.le_self_pow t.succ_ne_zero n)
  calc _ = S := by
        simp only [S, component]
        rw [lastLine, Random.map_bind, ← Random.bind_map _, Random.ex_map]
    _ ≤ _ := (le_div_iff₀ (by linarith)).2 (by linarith [mul_le_mul_of_nonneg_right large nonneg])

end PlantedClique.Pca
