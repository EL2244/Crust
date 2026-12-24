import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Relation
/-! # Cuts in a graph of inputs

`inp u` is the set of inputs of the node u. The results hold for every such graph, finite or not, acyclic or not. -/
namespace Vrf.Math.Cut
variable {V : Type} [DecidableEq V] (inp : V → Finset V)

/-- u feeds r through S: a path of inputs leads from r to u and stays in S. -/
def Feeds (S : Finset V) (r u : V) : Prop := Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ b ∈ inp a) r u
/-- The inputs of S from outside itself. -/
def outside (S : Finset V) : Finset V := S.biUnion inp \ S
/-- S contains r, every node of S feeds r through S, and S has at most k inputs from outside, v among them. -/
structure Opens (k : ℕ) (r v : V) (S : Finset V) : Prop where
  root : r ∈ S
  feeds : ∀ u ∈ S, Feeds inp S r u
  few : (outside inp S).card ≤ k
  among : v ∈ outside inp S
end Vrf.Math.Cut
