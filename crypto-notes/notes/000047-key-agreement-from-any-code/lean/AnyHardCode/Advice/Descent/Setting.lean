import AnyHardCode.Advice.Scale
import AnyHardCode.Basic.Groups
import Shared.Complexity.PermGroups

/-! # An object under a group of permutations -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups
open scoped Pointwise commutatorElement

/-- An object `x`, a group `G` of masks, and a transporter for its solvable subgroups. So that no side conditions are needed, all
permutations act on the objects. -/
structure Setting : Type 1 where
  (V X : Type)
  [fintype : Fintype V] [decidableEq : DecidableEq V] [codedPoints : Coded V]
  [action : MulAction (Perm V) X] [finite : Finite X] [codedObjects : Coded X]
  scale : Scale V
  G : Subgroup (Perm V)
  x : X
  transport : Subgroup (Perm V) → X → X → Perm V
  transports : ∀ R ≤ G, Group.IsSolvable R → ∀ g ∈ G, ∀ r ∈ R,
    transport R (g • x) (r • g • x) ∈ R ∧ transport R (g • x) (r • g • x) • g • x = r • g • x

attribute [instance] Setting.fintype Setting.decidableEq Setting.codedPoints Setting.action Setting.finite Setting.codedObjects

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {S : α → Setting}

/-- All of this is computed in polynomial time. -/
structure Setting.Efficient (e : α → Tree) (S : α → Setting) : Prop where
  points : Listed e fun a => (S a).V
  objects : Bounded e fun a => (S a).X
  action : PAction e (fun a => Perm (S a).V) fun a => (S a).X
  scale : PTime e fun a => (S a).scale
  group : PTime e fun a => (S a).G
  object : PTime e fun a => (S a).x
  transport : PTime (ext e fun a => Subgroup (Perm (S a).V) × (S a).X × (S a).X) fun p => (S p.1).transport p.2.1 p.2.2.1 p.2.2.2

theorem Setting.Efficient.pull (h : Efficient e S) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Efficient e' fun a => S (φ a) :=
  ⟨h.points.pull φ hφ, h.objects.pull φ hφ, h.action.pull φ hφ, h.scale.pull φ hφ, h.group.pull φ hφ, h.object.pull φ hφ,
    h.transport.pull (fun p : Σ a, Subgroup (Perm (S (φ a)).V) × (S (φ a)).X × (S (φ a)).X => ⟨φ p.1, p.2⟩)
      ((hφ.pull Sigma.fst ptree_ext).node PTime.var)⟩

theorem Setting.Efficient.ptime_transport {R : ∀ a, Subgroup (Perm (S a).V)} {y z : ∀ a, (S a).X} (h : Efficient e S)
    (hR : PTime e R) (hy : PTime e y) (hz : PTime e z) : PTime e fun a => (S a).transport (R a) (y a) (z a) :=
  h.transport.pull (fun a => ⟨a, R a, y a, z a⟩) (PTree.self.node (hR.node (hy.node hz)))

open Setting.Efficient in
attribute [ptime] points objects action scale group object ptime_transport

end AnyHardCode.Advice
