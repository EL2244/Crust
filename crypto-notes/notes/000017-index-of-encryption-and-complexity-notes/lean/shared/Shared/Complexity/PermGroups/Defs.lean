import Shared.Algebra.Groups.Pointwise
import Shared.Algebra.Groups.Subgroups

/-!
# The vocabulary of algorithms for permutation groups

One ambient group `A`, in practice a symmetric group, acts on points, tuples, sets of points and so on. The groups that
an algorithm handles are subgroups of `A`, and the sets on which they act are invariant finite sets of such objects.
-/

noncomputable section

namespace PermGroups

open Equiv MulAction

variable {A X : Type} [Group A] [MulAction A X]

/-- A group acts on tuples entry by entry. -/
scoped instance : MulAction A (List X) where
  smul g u := u.map (g • ·)
  one_smul u := show u.map _ = u by simp
  mul_smul g h u := show u.map _ = (u.map _).map _ by simp [mul_smul]

/-- `C` is empty or a coset of a subgroup. -/
def IsCoset (C : Set A) : Prop := ∀ ⦃a⦄, a ∈ C → ∀ ⦃b⦄, b ∈ C → ∀ ⦃c⦄, c ∈ C → a * b⁻¹ * c ∈ C

/-- The smallest coset that contains `S`. It is empty if `S` is. -/
def hull (S : Set A) : Set A := {g | ∀ C, IsCoset C → S ⊆ C → g ∈ C}

/-- `G` maps the set `W` to itself. -/
def Invariant (G : Subgroup A) (W : Finset X) : Prop := ∀ g ∈ G, ∀ p ∈ W, g • p ∈ W

open Classical in
/-- The orbit of `p` under `G`, as a finite set. -/
def orb [Fintype X] (G : Subgroup A) (p : X) : Finset X := {q | ∃ g ∈ G, g • p = q}

/-- The elements of `G` that fix every point of `S`. -/
def fixing (G : Subgroup A) (S : Finset X) : Subgroup A := G ⊓ fixingSubgroup A (S : Set X)

/-- The group of the permutations of `S` that are induced by elements of `G`. -/
def induced (G : Subgroup A) (S : Finset X) : Subgroup (Perm {p // p ∈ S}) where
  carrier := {σ | ∃ g ∈ G, ∀ p, (σ p).1 = g • p.1}
  one_mem' := ⟨1, G.one_mem, by simp⟩
  mul_mem' := fun ⟨g, hg, e⟩ ⟨h, hh, e'⟩ => ⟨g * h, G.mul_mem hg hh, fun p => by rw [Perm.mul_apply, e, e', mul_smul]⟩
  inv_mem' {σ} := fun ⟨g, hg, e⟩ => ⟨g⁻¹, G.inv_mem hg, fun p => eq_inv_smul_iff.2 (by rw [← e]; simp)⟩

/-- A Young subgroup is the product of the symmetric groups on its orbits. -/
def IsYoung {V : Type} [DecidableEq V] (J : Subgroup (Perm V)) : Prop := ∀ g ∈ J, ∀ v, swap v (g v) ∈ J

theorem smul_list_def (g : A) (u : List X) : g • u = u.map (g • ·) := rfl

theorem mem_orb [Fintype X] {G : Subgroup A} {p q : X} : q ∈ orb G p ↔ ∃ g ∈ G, g • p = q := by simp [orb]

theorem mem_fixing {G : Subgroup A} {S : Finset X} {g : A} : g ∈ fixing G S ↔ g ∈ G ∧ ∀ p ∈ S, g • p = p := by
  simp [fixing, mem_fixingSubgroup_iff]

theorem mem_induced {G : Subgroup A} {S : Finset X} {σ : Perm {p // p ∈ S}} :
    σ ∈ induced G S ↔ ∃ g ∈ G, ∀ p, (σ p).1 = g • p.1 := Iff.rfl

end PermGroups
