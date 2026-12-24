import Shared.Complexity.PermGroups.Canonical
import Shared.Complexity.PolyTime.Calculus.Finset
import Shared.Complexity.PolyTime.Calculus.Pull
import Shared.Complexity.PolyTime.Tactic

/-!
# Groups and cosets as data

A coset of permutations is written as its canonical generators. So subgroups and cosets are coded values like any
others, and "the kernel can be computed in polynomial time" is a statement about the kernel itself. A set of
permutations that is not a coset is written out in full, which spares us from carrying proofs inside of terms.
-/

noncomputable section

namespace PermGroups

open Complexity Equiv

variable {V : Type} [Coded V] [Fintype V] [DecidableEq V]

open Classical in
/-- What is written down of a set of permutations: the points, whether the set is a coset, and its generators. -/
def setCode (C : Set (Perm V)) : List V × Bool × Finset (Perm V) := (allOf V, decide (IsCoset C), generators C)

theorem setCode_injective : Function.Injective (setCode (V := V)) := fun C D h => by
  simp only [setCode, Prod.mk.injEq, true_and, decide_eq_decide] at h
  by_cases hC : IsCoset C
  · rw [← hC.hull_eq, ← hull_generators, h.2, hull_generators, (h.1.1 hC).hull_eq]
  · rw [← coe_generators_of_not_isCoset hC, h.2, coe_generators_of_not_isCoset (mt h.1.2 hC)]

scoped instance (priority := high) codedSet : Coded (Set (Perm V)) :=
  ⟨fun C => enc (setCode C), enc_injective.comp setCode_injective⟩

scoped instance codedSubgroup : Coded (Subgroup (Perm V)) :=
  ⟨fun G => enc (G : Set (Perm V)), enc_injective.comp SetLike.coe_injective⟩

/-- The action of the permutations of `V` on `X` can be computed in polynomial time. -/
def PAct {α : Type} (e : α → Tree) (V X : α → Type) [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, Coded (X a)]
    [∀ a, MulAction (Perm (V a)) (X a)] : Prop :=
  PTime (ext e fun a => Perm (V a) × X a) fun p => p.2.1 • p.2.2

theorem PAct.pull {α α' : Type} {e : α → Tree} {e' : α' → Tree} {V X : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
    [∀ a, Coded (X a)] [∀ a, MulAction (Perm (V a)) (X a)] (h : PAct e V X) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) : PAct e' (fun a => V (φ a)) fun a => X (φ a) :=
  PTime.pull h (fun p : Σ a, Perm (V (φ a)) × X (φ a) => ⟨φ p.1, p.2⟩) (hφ.ext_map fun a => Perm (V a) × X a)

end PermGroups
