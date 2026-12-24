import MatrixMortality.Background.Semigroups
import MatrixMortality.Background.Computing

/-! # Clearing denominators

Mortality and the action on the projective line ignore scalars, so a rational matrix `A` can be replaced by the integer
matrix `A.num`, which is `A` times the common denominator `A.den` of its entries. -/

namespace MatrixMortality

open Complexity Matrix

variable {S : Set (Mat 2 ℚ)} {A : Mat 2 ℚ}

theorem computable_num : TuringComputable (Matrix.num : Mat 2 ℚ → Mat 2 ℤ) := by
  have lcm (A : Mat 2 ℚ) : A.den = ((A 0 0).den.lcm <| (A 0 1).den.lcm <| (A 1 0).den.lcm <| (A 1 1).den.lcm 1) := rfl
  have entries (A : Mat 2 ℚ) : A.num = of fun i j => (A.den * A i j).num := rfl
  simp only [funext entries, lcm, Nat.lcm]
  computable

theorem den_pos (A : Mat 2 ℚ) : (0 : ℚ) < A.den := Nat.cast_pos.2 (Nat.pos_of_ne_zero A.den_ne_zero)

theorem cast_num (A : Mat 2 ℚ) : A.num.map (Int.cast : ℤ → ℚ) = (A.den : ℚ) • A :=
  (inv_smul_eq_iff₀ (den_pos A).ne').1 A.inv_denom_smul_num

theorem cast_det_num (A : Mat 2 ℚ) : (A.num.det : ℚ) = A.den ^ 2 * A.det := by
  rw [Int.cast_det, cast_num, det_smul, Fintype.card_fin]

theorem det_num_pos (h : 0 < A.det) : 0 < A.num.det := by
  rw [← Int.cast_pos (R := ℚ), cast_det_num]
  exact mul_pos (pow_pos (den_pos A) _) h

/-- A `2 × 2` integer matrix has rank one if and only if it is singular and not zero. -/
theorem rank_eq_one_iff {R : Mat 2 ℤ} : R.rank = 1 ↔ R ≠ 0 ∧ R.det = 0 := by
  have zero : R.rank = 0 ↔ R = 0 := by
    rw [rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    exact toLin'.map_eq_zero_iff
  have two : R.rank = 2 ↔ R.det ≠ 0 := by
    refine ⟨fun h singular => ?_, rank_of_det_ne_zero⟩
    obtain ⟨w, ne, zero⟩ := exists_mulVec_eq_zero_iff.2 singular
    have independent : LinearIndependent ℤ R.col :=
      linearIndependent_iff_card_eq_finrank_span.2 (h.symm.trans R.rank_eq_finrank_span_cols)
    exact ne (mulVec_injective_iff.2 independent (zero.trans R.mulVec_zero.symm))
  have := rank_le_width R
  rw [ne_eq, ← zero]
  omega

theorem rank_num {u v : Fin 2 → ℚ} (hu : u ≠ 0) (hv : v ≠ 0) : (vecMulVec v u).num.rank = 1 := by
  refine rank_eq_one_iff.2 ⟨by simp [num_eq_zero_iff, hu, hv], ?_⟩
  rw [← Int.cast_eq_zero (α := ℚ), cast_det_num, det_vecMulVec, mul_zero]

theorem mortal_num_iff : Mortal (Matrix.num '' S) ↔ Mortal S := by
  have multiple (l : List (Mat 2 ℚ)) :
      (l.map Matrix.num).prod.map Int.cast = (l.map fun A => (A.den : ℚ)).prod • l.prod := by
    induction l with
    | nil => simp
    | cons A l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [map_mul_intCast, ih, cast_num, smul_mul_smul_comm]
  have zero (W : Mat 2 ℤ) : W = 0 ↔ W.map (Int.cast : ℤ → ℚ) = 0 := by simp [← Matrix.ext_iff]
  conv_rhs => rw [← S.image_id]
  simp only [Mortal, mem_closure_image, zero, multiple]
  simp [Matrix.den_ne_zero]

/-- Every Möbius transformation over ℚ is given by an integer matrix. -/
theorem exists_integer_matrix (A : GL (Fin 2) ℚ) :
    ∃ B : GL (Fin 2) ℚ, (∀ i j, ∃ k : ℤ, B i j = k) ∧ ∀ x : OnePoint ℚ, B • x = A • x := by
  have ne := (den_pos A).ne'
  refine ⟨.mkOfDetNeZero ((A.val.den : ℚ) • A.val) (by simp [ne, A.det_ne_zero]),
    fun i j => ⟨_, (congrFun₂ (cast_num A) i j).symm⟩, fun x => ?_⟩
  cases x <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite, mul_assoc, ← mul_add, mul_div_mul_left, ne]

end MatrixMortality
