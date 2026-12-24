import WalkingOut.Statements
import WalkingOut.Staircases.Codes.Circuits

/-!
# Codes form a staircase (Section 9.1)

The group is `GL_n`, the masks are the monomial maps, and the moves are those of the walk on codes. The paper only sketches
Bob's rule. It has to work from every code and with a new mask at each step, so the public stairs of Section 7 will not
do. The folder `Staircases/Codes` has the proof in four steps.

1. `Relations`: a relation among the columns can be shortened, move by move, until it says that one column is zero.
2. `ZeroColumns`: a uniform code rarely has a zero column.
3. `Valid`: so the conditions of Definition 9.1 hold. Hiding is decisional code equivalence.
4. `Circuits`: everything is efficient.
-/

namespace WalkingOut
open Complexity CodeStaircase

/-- **Codes form a staircase** that meets every hypothesis of Theorem 9.3. -/
theorem codes_form_a_staircase : Statements.CodesFormAStaircase := by
  obtain ⟨c, efficient, large_exponent⟩ := (staircase_efficient.and (Filter.eventually_ne_atTop 0)).exists
  refine ⟨c * 13, fun F _ _ _ _ n k pos lt large => ?_⟩
  have := Fact.mk lt
  let p : Parameters := { F, n, k, lam := 0 }
  let x : Code F n k := baseCode 0
  have fast : (staircase x).Efficient (p.size ^ c) := efficient p x
  have room : p.size ^ c ≤ (p.size ^ c) ^ 13 := Nat.le_self_pow (by norm_num) _
  rw [pow_mul]
  refine ⟨staircase x, ⟨rfl, ⟨_, rfl⟩, rfl, fun _ _ => rfl⟩, ⟨staircase_valid x large, ?preserved, hiding_iff x⟩,
    fun g => ?action, fast.test.mono room, fast.sized pos (p.two_le_size.trans (Nat.le_self_pow large_exponent _))⟩
  case preserved =>
    rintro y _ ⟨mask, rfl⟩
    exact hasZeroColumn_mask y mask
  case action => exact (fast.action.comp_proj (IsProj.id.prodMk (.const g))).mono room

end WalkingOut
