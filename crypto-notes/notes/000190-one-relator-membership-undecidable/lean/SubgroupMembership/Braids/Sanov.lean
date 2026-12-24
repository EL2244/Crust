import Shared.Algebra.Groups.ReducedWords

/-! # Sanov's theorem: the squares of two shears of the plane generate a free group -/

namespace SubgroupMembership

open scoped MatrixGroups

/-- The horizontal and the vertical shear. -/
def shear : Fin 2 → SL(2, ℤ) := ![⟨!![1, 1; 0, 1], by decide⟩, ⟨!![1, 0; -1, 1], by decide⟩]

namespace Sanov

/-- The axes and the diagonals cut the plane into four closed double cones, one for each shear and one for its inverse. -/
def InCone : Fin 2 × Bool → ℤ → ℤ → Prop
  | (0, true), x, y => y ∈ Set.uIcc 0 x
  | (0, false), x, y => y ∈ Set.uIcc 0 (-x)
  | (1, true), x, y => x ∈ Set.uIcc 0 (-y)
  | (1, false), x, y => x ∈ Set.uIcc 0 y

/-- The squares of the shears, and their inverses. -/
theorem letter_eq : ∀ a : Fin 2 × Bool, (cond a.2 (shear a.1 ^ 2) (shear a.1 ^ 2)⁻¹).val =
    if a.1 = 0 then !![1, cond a.2 2 (-2); 0, 1] else !![1, 0; cond a.2 (-2) 2, 1] := by decide

/-- **Sanov's theorem.** Each of these four matrices takes every cone, except that of its inverse, into its own. So both
columns of a reduced product lie in the cone of its first factor, and the product is not the identity. -/
theorem injective : Function.Injective (FreeGroup.lift fun i => shear i ^ 2) := by
  refine FreeGroup.injective_lift_of_pingPong _ (fun a => {M : SL(2, ℤ) | ∀ k, InCone a (M 0 k) (M 1 k)}) 1 ?_ ?_ ?_
  · simp [InCone, Fin.forall_fin_two]
  · intro a
    rw [smul_eq_mul, mul_one, Set.mem_ofPred_eq, letter_eq]
    fin_cases a <;> simp [InCone, Fin.forall_fin_two]
  · intro a b ne M columns k
    have column := columns k
    rw [smul_eq_mul, Matrix.SpecialLinearGroup.coe_mul, letter_eq, Matrix.mul_apply, Matrix.mul_apply]
    fin_cases a <;> fin_cases b <;> simp [InCone, Set.mem_uIcc] at column ne ⊢ <;> omega

end Sanov

end SubgroupMembership
