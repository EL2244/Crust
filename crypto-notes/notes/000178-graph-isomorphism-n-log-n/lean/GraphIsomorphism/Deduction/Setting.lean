import GraphIsomorphism.Groups.Definitions
import GraphIsomorphism.Strings.Basic

/-! The setting of a deduction (Section 7.1), the instances that it may solve, and what it achieves. -/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv PermGroups Nat

section
variable {V Ω X L : Type} [MulAction (Perm V) Ω] [DecidableEq X] [MulAction (Perm V) X]

/-- The instance `J` is reduced with respect to `I` and a giant representation with `s` parts (Definition 7.3). Its
group has lost the alternating groups, which is expressed by the order of the group that it induces on `Γ`. -/
structure Reduced (I : Instance V Ω L) (parts : Finset (Finset X)) (J : Instance V Ω L) : Prop where
  subset : J.window ⊆ I.window
  invariant : Invariant J.group J.window
  cut : CutByString I.window (fixingSubgroup (Perm V) (ground parts : Set X)) I.group J.group
  order : Nat.card (induced J.group (ground parts)) ≤ (2 * parts.card)!

/-- The outcome of a deduction: all the isomorphisms lie in the coset `g H` of a proper subgroup that contains the
kernel on `Γ`. -/
structure Narrows (I : Instance V Ω L) (Γ : Finset X) (g : Perm V) (H : Subgroup (Perm V)) : Prop where
  mem : g ∈ I.group
  lt : H < I.group
  kernel_le : fixing I.group Γ ≤ H
  contains : ∀ σ ∈ I.solution, g⁻¹ * σ ∈ H

end

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V Ω X L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)]
  [∀ a, MulAction (Perm (V a)) (Ω a)] [∀ a, Coded (X a)] [∀ a, DecidableEq (X a)] [∀ a, MulAction (Perm (V a)) (X a)]
  [∀ a, Coded (L a)]

/-- An instance `I` with a giant representation on `k` points is given, there is time `k ^ O(log n)`, and reduced
instances can be solved at `unit` times their weight. The weight falls by the factor `D ≥ k ^ 8` whenever `Λ` falls by
one, so that the prices carry the finer count of Lemma 7.9. -/
structure GiantCase (O : α → Oracle) (e : α → Tree) (I : ∀ a, Instance (V a) (Ω a) (L a))
    (parts : ∀ a, Finset (Finset (X a))) (D unit : α → ℕ) : Prop where
  effective : Effective e V Ω L
  action : PAct e V X
  ptime_instance : PTime e I
  ptime_parts : PTime e parts
  time : PBound e fun a => (ground (parts a)).card ^ lg (Fintype.card (Ω a))
  invariant : ∀ a, Invariant (I a).group (I a).window
  giant : ∀ a, IsGiantOn (I a).group (parts a)
  nonempty : ∀ a, (parts a).Nonempty
  base : ∀ a, (ground (parts a)).card ^ 8 ≤ D a
  solves : Solves O e (fun a => Reduced (I a) (parts a)) fun a J => unit a * weight (D a) J.group J.window

end GraphIsomorphism
