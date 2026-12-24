import Mathlib

/-!
# Perfect groups and free groups

A perfect group has no nontrivial homomorphism to a solvable one, and a perfect free group is trivial.
-/

namespace RelationGap

open Subgroup

variable {Γ E Q : Type} [Group Γ] [Group E] [Group Q]

theorem fg_map {P : Subgroup Γ} (h : P.FG) (f : Γ →* Q) : (P.map f).FG :=
  (fg_iff_submonoid_fg _).2 (((fg_iff_submonoid_fg _).1 h).map f)

/-- A homomorphism from a perfect group to a solvable one is trivial. -/
theorem hom_eq_one_of_perfect [Group.IsPerfect Γ] [Group.IsSolvable Q] (f : Γ →* Q) (g : Γ) : f g = 1 :=
  have := Group.IsPerfect.range f
  have : Subsingleton f.range :=
    not_nontrivial_iff_subsingleton.1 fun _ => Group.IsPerfect.not_isSolvable f.range inferInstance
  congrArg Subtype.val (Subsingleton.elim (f.rangeRestrict g) 1)

variable (Γ) in
/-- A free group that has a generator maps onto ℤ, so it is not perfect. -/
theorem subsingleton_of_perfect_of_free [Group.IsPerfect Γ] [IsFreeGroup Γ] : Subsingleton Γ := by
  have empty (x : IsFreeGroup.Generators Γ) : False := by
    simpa using hom_eq_one_of_perfect (IsFreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)) (IsFreeGroup.of x)
  have : MonoidHom.id Γ = 1 := IsFreeGroup.ext_hom fun x => (empty x).elim
  exact subsingleton_of_forall_eq 1 (DFunLike.congr_fun this)

/-- A homomorphism out of a free group lifts along every surjection. -/
theorem exists_lift_of_free [IsFreeGroup Γ] {p : E →* Q} (hp : Function.Surjective p) (f : Γ →* Q) :
    ∃ f' : Γ →* E, ∀ g, p (f' g) = f g := by
  choose σ hσ using hp
  let f' : Γ →* E := IsFreeGroup.lift fun x => σ (f (IsFreeGroup.of x))
  exact ⟨f', DFunLike.congr_fun (IsFreeGroup.ext_hom (f := p.comp f') (g := f) (by simp [f', hσ]))⟩

end RelationGap
