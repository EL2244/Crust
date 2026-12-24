import Foundations.Prob.Plant
import LearningDnf.ManyKeys.Levels

/-! # Instances of the hint problem, prepared for garbling -/

noncomputable section
namespace LearningDnf.ManyKeys
open Pke Finset

/-- A hard distribution of instances in which every node of the circuit has two labels, which are strings indexed by κ. A
node is an input or a gate, and its value selects its active label. The reduction knows the bits `known` and both labels
of every node, but it cannot tell the value of the first node.

It also knows a rule that computes each bit of an active label from the values of two nodes. For a gate these are its
predecessors, and the rule reads the gate's labels. For an input, the bit is itself the value of an output gate. -/
structure HardInstances (κ : Type) [Fintype κ] (nodes L : ℕ) : Type 1 where
  Node : Type
  Known : Type
  [fintype : Fintype Node]
  [finite : Finite Known]
  few : Fintype.card Node ≤ nodes
  first : Node
  rank : Node → ℕ
  left : Node → κ → Node
  right : Node → κ → Node
  rule : Node → κ → F2 → F2 → (Known → F2) × (F2 → κ → F2) → F2
  circuit : ∀ w β d₀ d₁, HasCirc (rule w β d₀ d₁) 3
  acyclic : ∀ w β, rank (left w β) < rank w ∧ rank (right w β) < rank w ∨
    ∀ d₀ d₁ o Y Y', rule w β d₀ d₁ (o, Y) = rule w β d₀ d₁ (o, Y')
  Secret : Coins
  known : Secret → Known → F2
  value : Secret → Node → F2
  label : Secret → Node → κ → F2
  follows : ∀ σ w β Y, Y (value σ w) = label σ w →
    rule w β (value σ (left w β)) (value σ (right w β)) (known σ, Y) = label σ w β
  hard : Alike L
    (law fun p : Secret × (Node → F2 → κ → F2) => ((known p.1, plant₂ (label p.1) (value p.1) p.2), value p.1 first + 1))
    (law fun p : Secret × (Node → F2 → κ → F2) => ((known p.1, plant₂ (label p.1) (value p.1) p.2), value p.1 first))

attribute [instance] HardInstances.fintype HardInstances.finite

end LearningDnf.ManyKeys
