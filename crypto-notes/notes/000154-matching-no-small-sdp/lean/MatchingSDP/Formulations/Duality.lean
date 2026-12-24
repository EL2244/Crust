import Shared.LinearAlgebra.Loewner
import Shared.Probability.Duality.Separation

/-!
# Strong duality for semidefinite programs

If the identity matrix is feasible, then every affine function that is nonnegative on the feasible region has a
certificate: there it equals `tr (A Y) + μ`, with `A` psd and `μ ≥ 0`. The proof is the textbook one, by a separating
hyperplane.
-/

namespace MatchingSDP

open Matrix

variable {m : Type} [Fintype m] [DecidableEq m] {L : AffineSubspace ℝ (Matrix m m ℝ)} {s : Matrix m m ℝ →ᵃ[ℝ] ℝ}

private theorem nonneg_of_nonneg_on_ray {b c : ℝ} (h : ∀ t > 0, 0 ≤ b + t * c) : 0 ≤ b ∧ 0 ≤ c := by
  have hc : 0 ≤ c := by
    by_contra! hc
    have := h ((|b| + 1) / -c) (div_pos (by positivity) (neg_pos.2 hc))
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hc.ne] at this
    linarith [le_abs_self b]
  refine ⟨not_lt.1 fun hb => ?_, hc⟩
  obtain ⟨t, ht, small⟩ := exists_pos_mul_lt (neg_pos.2 hb) c
  linarith [h t ht]

/-- The psd cone is its own dual. -/
theorem posSemidef_of_trace_mul_nonneg {W : Matrix m m ℝ}
    (h : ∀ X : Matrix m m ℝ, (X + Xᵀ).PosSemidef → 0 ≤ (W * X).trace) : W.PosSemidef := by
  have le (i j : m) : W i j ≤ W j i := by
    have := h (vecMulVec (Pi.single i 1) (Pi.single j 1) - vecMulVec (Pi.single j 1) (Pi.single i 1))
      (by simpa using PosSemidef.zero)
    simpa [mul_sub, mul_vecMulVec] using this
  refine .of_dotProduct_mulVec_nonneg (ext fun i j => (le j i).antisymm (le i j)) fun x => ?_
  have psd : (vecMulVec x x).PosSemidef := by simpa using posSemidef_vecMulVec_self_star x
  simpa [mul_vecMulVec, dotProduct_comm] using h (vecMulVec x x) (psd.add psd.transpose)

omit [DecidableEq m] in
/-- Lagrange multipliers. Consider the pairs `(X, a)` such that the program has a value below `a` when `X + Xᵀ` is added
to its matrix. They form a convex set without the origin, so they lie on one side of a hyperplane. -/
theorem exists_multipliers (feasible : ∃ Y ∈ L, Y.PosSemidef) (valid : ∀ Y ∈ L, Y.PosSemidef → 0 ≤ s Y) :
    ∃ (W : Matrix m m ℝ) (l : ℝ), ¬(W = 0 ∧ l = 0) ∧
      ∀ X : Matrix m m ℝ, ∀ Y ∈ L, (Y + (X + Xᵀ)).PosSemidef → ∀ a > s Y, 0 ≤ (W * X).trace + l * a := by
  let X (p : Option (m × m) → ℝ) : Matrix m m ℝ := of fun i j => p (some (j, i))
  let C := {p | ∃ Y ∈ L, (Y + (X p + (X p)ᵀ)).PosSemidef ∧ s Y < p none}
  have convex : Convex ℝ C := by
    rintro p ⟨Y, hY, psd, lt⟩ q ⟨Y', hY', psd', lt'⟩ a b ha hb hab
    refine ⟨a • Y + b • Y', L.convex hY hY' ha hb hab, ?_, ?_⟩
    · convert (psd.smul ha).add (psd'.smul hb) using 1
      ext i j
      simp [X]
      ring
    · simp only [Convex.combo_affine_apply hab, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      obtain rfl | ha := ha.eq_or_lt
      · simp_all
      · exact add_lt_add_of_lt_of_le (by gcongr) (by gcongr)
  have mem (X : Matrix m m ℝ) (Y) (hY : Y ∈ L) (psd : (Y + (X + Xᵀ)).PosSemidef) (a) (ha : s Y < a) :
      (fun o => o.elim a fun p => X p.2 p.1) ∈ C := ⟨Y, hY, psd, ha⟩
  have origin : 0 ∉ C := fun ⟨Y, hY, psd, lt⟩ => (valid Y hY (by simpa [show X 0 = 0 from rfl] using psd)).not_gt lt
  obtain ⟨Y, hY, psd⟩ := feasible
  obtain ⟨w, ne, hw⟩ := convex.separate_zero ⟨_, mem 0 Y hY (by simpa) _ (lt_add_one _)⟩ origin
  refine ⟨(X w)ᵀ, w none, fun zero => ne (funext ?_), fun Z Y hY psd a ha => ?_⟩
  · rintro (_ | ⟨i, j⟩)
    exacts [zero.2, congrFun₂ zero.1 i j]
  · simpa [dotProduct, Fintype.sum_option, Fintype.sum_prod_type, trace, Matrix.mul_apply, X, add_comm]
      using hw _ (mem Z Y hY psd a ha)

/-- The dual program has a solution of nonnegative value. Because the identity is feasible, the multiplier of the
objective is not zero, and we can divide by it. -/
theorem exists_dual_solution (one : 1 ∈ L) (valid : ∀ Y ∈ L, Y.PosSemidef → 0 ≤ s Y) :
    ∃ A : Matrix m m ℝ, A.PosSemidef ∧ ∀ Y ∈ L, Yᵀ = Y → (A * Y).trace ≤ s Y := by
  obtain ⟨W, l, ne, side⟩ := exists_multipliers ⟨1, one, .one⟩ valid
  replace side (X Y) (hY : Y ∈ L) (psd : (Y + (X + Xᵀ)).PosSemidef) : 0 ≤ (W * X).trace + l * s Y ∧ 0 ≤ l :=
    nonneg_of_nonneg_on_ray fun t ht => by linarith [side X Y hY psd (s Y + t) (by linarith)]
  have psd : W.PosSemidef := posSemidef_of_trace_mul_nonneg fun X hX =>
    And.right <| nonneg_of_nonneg_on_ray (b := l * s 1) fun t ht => by
      simpa [add_comm] using (side (t • X) 1 one (by simpa using PosSemidef.one.add (hX.smul ht.le))).1
  have bound (Y) (hY : Y ∈ L) (symm : Yᵀ = Y) : (W * Y).trace ≤ 2 * l * s Y := by
    have cancel : Y + ((-2⁻¹ : ℝ) • Y + ((-2⁻¹ : ℝ) • Y)ᵀ) = 0 := by
      rw [transpose_smul, symm, ← add_smul]
      norm_num
    have := (side ((-2⁻¹ : ℝ) • Y) Y hY (by rw [cancel]; exact .zero)).1
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul] at this
    linarith
  have pos : 0 < l := (side 0 1 one (by simpa using PosSemidef.one)).2.lt_of_ne' fun zero =>
    ne ⟨psd.trace_eq_zero_iff.1 (psd.trace_nonneg.antisymm' (by simpa [zero] using bound 1 one)), zero⟩
  refine ⟨(2 * l)⁻¹ • W, psd.smul (by positivity), fun Y hY symm => ?_⟩
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, inv_mul_le_iff₀ (by positivity)]
  exact bound Y hY symm

/-- **Strong duality**, for a program in which the identity matrix is feasible. -/
theorem exists_certificate (one : 1 ∈ L) (valid : ∀ Y ∈ L, Y.PosSemidef → 0 ≤ s Y) :
    ∃ (A : Matrix m m ℝ) (μ : ℝ), A.PosSemidef ∧ 0 ≤ μ ∧ ∀ Y ∈ L, Y.PosSemidef → s Y = (A * Y).trace + μ := by
  obtain ⟨A, hA, le⟩ := exists_dual_solution one valid
  refine ⟨A, s 1 - A.trace, hA, by simpa using le 1 one, fun Y hY psd => ?_⟩
  -- The gap between the two sides is nonnegative on the whole line through `1` and `Y`, so it is constant.
  have symm : Yᵀ = Y := psd.isHermitian
  have line (t : ℝ) : 0 ≤ (s 1 - A.trace) + t * (s Y - (A * Y).trace - (s 1 - A.trace)) := by
    have mem := AffineMap.lineMap_mem t one hY
    rw [AffineMap.lineMap_apply_module] at mem
    have := le _ mem (by simp [symm])
    simp only [Convex.combo_affine_apply (sub_add_cancel 1 t), mul_add, Matrix.mul_smul, mul_one, trace_add, trace_smul,
      smul_eq_mul] at this
    linarith
  have forward := (nonneg_of_nonneg_on_ray fun t _ => line t).2
  have backward := (nonneg_of_nonneg_on_ray fun t _ => (line (-t)).trans_eq (congrArg _ (neg_mul_comm ..))).2
  linarith

end MatchingSDP
