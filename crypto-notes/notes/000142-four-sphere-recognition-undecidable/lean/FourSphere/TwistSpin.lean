import FourSphere.TwistSpin.Group
import FourSphere.TwistSpin.Trefoil

/-!
# The twist-spun trefoils

The blocks of the paper are Zeeman's twist spins of the trefoil. They are built here as explicit PL 2-spheres in `ℝ⁴`,
with product neighbourhoods.

* `Lattice`, `Turtle`, `Boxes` and `Trefoil` tie a trefoil in the cubic lattice, and compute its group from a cover of
  its complement by boxes.
* `Rotation` and `Spinning` twist-spin any long knot inside a tube around the unknot, and `Unknot` places that tube in
  `ℝ⁴`.
* `Group` computes the group of a twist spin.
-/
namespace FourSphere

open TwistSpin Multiplicative
open FreeGroup (of)

/-- Setting a central generator equal to `μ⁻ⁿ` is the same as making `μⁿ` central. -/
private theorem exists_quotient_block (n : ℕ) : ∃ f : Multiplicative ℤ × TrefoilGroup →* BlockGroup n,
    IsQuotientBy f {(ofAdd 1, .of 0 ^ n)} ∧ f (1, .of 0) = BlockGroup.μ n := by
  have braid : (.of 0 * .of 1 * .of 0 : BlockGroup n) = .of 1 * .of 0 * .of 1 :=
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (x := of 0 * of 1 * of 0) (y := of 1 * of 0 * of 1) (.inl rfl)
  have twist : (.of 0 ^ n * .of 1 : BlockGroup n) = .of 1 * .of 0 ^ n :=
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (x := of 0 ^ n * of 1) (y := of 1 * of 0 ^ n) (.inr rfl)
  have central (g : BlockGroup n) : Commute (.of 0 ^ n) g :=
    PresentedGroup.generated_by _ (.centralizer {(.of 0 : BlockGroup n) ^ n})
      (by simpa [Subgroup.mem_centralizer_singleton_iff, ← pow_succ, ← pow_succ'] using twist.symm) g _ rfl
  let ι : TrefoilGroup →* BlockGroup n := PresentedGroup.toGroup (f := .of) (by simpa using mul_inv_eq_one.2 braid)
  let f : Multiplicative ℤ × TrefoilGroup →* BlockGroup n :=
    (zpowersHom _ (.of 0 ^ n)⁻¹).noncommCoprod ι fun _ _ => (central _).inv_left.zpow_left _
  have value (a g) : f (a, g) = (.of 0 ^ n)⁻¹ ^ a.toAdd * ι g := rfl
  have generator (i) : f (1, .of i) = .of i := by simp [value, ι]
  refine ⟨f, ⟨PresentedGroup.generated_by _ f.range fun i => ⟨_, generator i⟩,
    le_antisymm ?_ (Subgroup.normalClosure_le_normal (by simp [value, ι]))⟩, generator 0⟩
  -- the relations of the block hold in the quotient
  have quotient := IsQuotientBy.mk' {((ofAdd 1, .of 0 ^ n) : Multiplicative ℤ × TrefoilGroup)}
  generalize QuotientGroup.mk' (Subgroup.normalClosure
    {((ofAdd 1, .of 0 ^ n) : Multiplicative ℤ × TrefoilGroup)}) = π at quotient
  have power : π (1, .of 0) ^ n = π ((ofAdd 1)⁻¹, 1) := by
    rw [← mul_one (π ((ofAdd 1)⁻¹, 1)), ← quotient.eq_one rfl, ← map_mul, ← map_pow]; simp
  obtain ⟨g, hg⟩ : ∃ g : BlockGroup n →* _, ∀ i, g (.of i) = π (1, .of i) := by
    refine ⟨PresentedGroup.toGroup (f := fun i => π (1, .of i)) ?_, fun _ => PresentedGroup.toGroup.of _⟩
    rintro _ (rfl | rfl) <;> simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, mul_inv_eq_one, power]
    · simp [← map_mul, TrefoilGroup.braid]
    · simp [← map_mul]
  have factors : g.comp ι = π.comp (.inr _ _) := PresentedGroup.ext (by simp [ι, hg])
  rintro ⟨a, x⟩ (one : f (a, x) = 1)
  refine quotient.ker.le (show π (a, x) = 1 from ?_)
  rw [← map_one g, ← one, value, map_mul, map_zpow, map_inv, map_pow, hg, power, ← g.comp_apply, factors, ← map_inv,
    ← map_zpow, π.comp_apply, ← map_mul]
  congr 1
  ext <;> simp

/-- **Zeeman's twist-spun trefoil**, and its group. -/
theorem isKnotGroup_block (n : ℕ) : IsKnotGroup (BlockGroup n) (BlockGroup.μ n) := by
  obtain ⟨m, meridian⟩ := exists_marking_trefoil
  obtain ⟨f, quotient, eq⟩ := exists_quotient_block n
  exact eq ▸ isLongKnot_trefoil.isKnotGroup m meridian quotient

/-- The boundary of a 3-dimensional cube is a 2-knot with an infinite cyclic group. -/
theorem exists_unknot : ∃ S, HasGroup S (fun _ : Unit => Multiplicative.ofAdd (1 : ℤ)) ∧
    core S = {y : R 4 | y 3 = 0 ∧ ‖y‖ = 1 / 2} := ⟨_, hasGroup_unknot, core_unknot⟩

end FourSphere
