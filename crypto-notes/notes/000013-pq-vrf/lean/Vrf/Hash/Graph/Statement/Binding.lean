import Vrf.Hash.Graph.Statement.Trees
/-! # Why an output reads checked nodes only: two outputs give a collision -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Vrf.Core Finset
variable {V Val Q ι : Type} {R : Q → Type}

/-- The point of a node determines the values of its inputs. -/
def Dag.Binding (D : Dag V Val R) : Prop := ∀ v l l', l.length = (D.inputs v).length → l'.length = (D.inputs v).length →
  D.point v l = D.point v l' → l = l'
/-- Makes the hashes of both verifiers, and names a node that got one value from two lists of inputs, with these lists. -/
def HashGraph.finder (G : HashGraph V Val ι R) (i : ι) (pk π π' : View V Val) : Prog Q R (Option (V × List Val × List Val)) := do
  let w ← G.compute (G.redo i) (pk.merge (π.only (G.proof i)))
  let w' ← G.compute (G.redo i) (pk.merge (π'.only (G.proof i)))
  pure ((((G.redo i).toList.filter (fun v => w v = w' v)).map fun v =>
    (v, (G.inputs v).filterMap w, (G.inputs v).filterMap w')).find? fun c => c.2.1 ≠ c.2.2)
/-- Under g the verifier accepts both proofs for one key and input, with different outputs. -/
def HashGraph.Forked (G : HashGraph V Val ι R) {In Out : Type} (slot : In → ι) (out : In → View V Val → Prog Q R Out)
    (g : (x : Q) → R x) (pk : View V Val) (x : In) (π π' : View V Val) : Prop :=
  ∃ y y', y ≠ y' ∧ fixed g (G.verify slot out pk x π) = .pure (some y) ∧ fixed g (G.verify slot out pk x π') = .pure (some y')

/-- **Uniqueness under any key** that has a value for each public node, and any fixed hash. The finder makes at most 2T hashes.
In a binding graph its two points differ, and give the node one value. -/
def Unique : Prop := ∀ (V Val ι Q In Out : Type) (R : Q → Type) (G : HashGraph V Val ι R) (slot : In → ι)
  (out : In → View V Val → Prog Q R Out) (pk : View V Val) x π π', G.Valid → (∀ v ∈ G.pub, pk v ≠ none) →
  (G.finder (slot x) pk π π').Calls (fun _ => true) (2 * (G.redo (slot x)).card) ∧
  ∀ g, G.Forked slot out g pk x π π' → ∃ v ∈ G.redo (slot x), ∃ l l', fixed g (G.finder (slot x) pk π π') = .pure (some (v, l, l')) ∧
    l ≠ l' ∧ G.read v _ (g (G.point v l)) = G.read v _ (g (G.point v l')) ∧ (G.Binding → G.point v l ≠ G.point v l')
/-- Chain trees are binding and read whole answers, so the finder names a collision. A table holds 16-byte nodes in 32 bytes and
is not binding. Its uniqueness is Table.Extracts. -/
def ChainsBind : Prop := ∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) (P h L d : ℕ),
  (chains e P h L d).Binding ∧ ∀ v x y, (chains e P h L d).read v x y = y
end Vrf.Hash.Graph
