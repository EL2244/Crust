import OneHardCode.Definitions
import OneHardCode.Rules.Circuits
import OneHardCode.Blocks.Reductions
import Shared.Cryptography.Noise.Elimination

/-! # Gaussian elimination on fewer columns than the distance of the code -/

noncomputable section
namespace OneHardCode.WorstCase
open Complexity Cryptography Matrix Fintype

variable {n D D' : ℕ} {H : Mat n n}

/-- Any `D` columns of `H` are independent. -/
def IndependentColumns (H : Mat n n) (D : ℕ) : Prop := ∀ z, hammingNorm z ≤ D → H *ᵥ z = 0 → z = 0

theorem IndependentColumns.mono (h : IndependentColumns H D) (le : D' ≤ D) : IndependentColumns H D' :=
  fun z light => h z (light.trans le)

theorem IndependentColumns.of_distance {x : ℝ} (h : (LinearCode.ofParityCheck H).DistanceAtLeast x) (lt : D < x) :
    IndependentColumns H D :=
  fun z light zero => by_contra fun ne => lt.not_ge ((h z zero ne).trans (Nat.cast_le.2 light))

/-- A left inverse of the columns that `U` marks, if they are independent. -/
def solve (U : Str n) (H : Mat n n) : Mat n n := diagonal U * Noise.generalizedInverse (H * diagonal U)

theorem solve_mulVec {U z : Str n} (h : IndependentColumns H D) (few : hammingNorm U ≤ D) (inside : ∀ i, U i = 0 → z i = 0) :
    solve U H *ᵥ H *ᵥ z = z := by
  have fixed : diagonal U *ᵥ z = z := funext fun i => by
    rcases F2.eq_zero_or_one (U i) with e | e <;> simp [mulVec_diagonal, e, inside]
  have light : hammingNorm (solve U H *ᵥ H *ᵥ z - z) ≤ hammingNorm U := hammingNorm_le_card fun i unmarked => by
    have zero : U i = 0 := by simpa using unmarked
    simp only [solve, ← mulVec_mulVec, Pi.sub_apply, mulVec_diagonal, zero, zero_mul, inside i zero, sub_zero]
  refine sub_eq_zero.1 (h _ (light.trans few) ?_)
  have := congrArg (· *ᵥ z) (Noise.mul_generalizedInverse_mul (H * diagonal U))
  simp only [← mulVec_mulVec, fixed] at this
  simp only [solve, mulVec_sub, ← mulVec_mulVec, this, sub_self]

theorem ands_solve (large : 16 ≤ n) : Ands (fun x : Str n × Mat n n => solve x.1 x.2) (n ^ 8) := by
  have scale := Scale.of_large large
  have inverse : Ands (Noise.generalizedInverse : Mat n n → _) _ := .of_hasCirc <|
    Noise.hasCirc_generalizedInverse ringCirc_F2 (IsProj.op (fun x _ => x⁻¹) IsProj.id IsProj.id) (card_fin n).le (card_fin n).le
  have select : Ands (fun x : Str n × Mat n n => diagonal x.1) 0 :=
    .of_affine ((AffineIn.refl _).fst.additive diagonal fun _ _ => (diagonal_add _ _).symm)
  have : 21 ≤ n ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left large 2)
  exact (select.map₂ (inverse.comp ((Ands.affine fun x : Str n × Mat n n => x.2).map₂ select (· * ·))) (· * ·)).mono
    (by simp only [dim_matrix]; powers scale)

end OneHardCode.WorstCase
