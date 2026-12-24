import Vrf.Core.Statement.Scheme
/-! # Hash graphs

A node is a secret, or the answer to one oracle call whose point is made from public constants and the values of other nodes.
Keys, proofs and stored states are sets of whole nodes. No node is an XOR of nodes, and no proof sends a piece of a node:
such schemes are outside this class, and nothing here speaks of them. -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Vrf.Core
variable {V Val Q ι : Type} {R : Q → Type}

/-- The nodes. A hashed node v calls the oracle at point v on the values of its inputs, and read makes its value from the
answer (all of it, or a prefix for a shorter node). rank makes the graph acyclic. -/
structure Dag (V Val : Type) {Q : Type} (R : Q → Type) where
  (hashed : V → Bool) (inputs : V → List V) (point : V → List Val → Q) (read : V → (x : Q) → R x → Val) (rank : V → ℕ)
  below : ∀ v, ∀ u ∈ inputs v, rank u < rank v
/-- The values of some nodes. -/
abbrev View (V Val : Type) := V → Option Val
def View.only (A : Finset V) (w : View V Val) : View V Val := fun v => if v ∈ A then w v else none
def View.merge (w w' : View V Val) : View V Val := fun v => (w v).or (w' v)
/-- The values f on the set A. -/
def view (f : V → Val) (A : Finset V) : View V Val := View.only A fun v => some (f v)

namespace Dag
variable (D : Dag V Val R)
/-- One hash. -/
def hash (v : V) (l : List Val) : Prog Q R Val := D.read v _ <$> call (D.point v l)
/-- The value of a node under the secrets s, by calls of the oracle. -/
def value (s : V → Val) (v : V) : Prog Q R Val :=
  if D.hashed v then (D.inputs v).attach.mapM (fun u => value s u.1) >>= D.hash v else pure (s v)
termination_by D.rank v
decreasing_by exact D.below v u.1 u.2
/-- The value of a node under the secrets s and the fixed hash g. -/
def val (g : (x : Q) → R x) (s : V → Val) (v : V) : Val :=
  if D.hashed v then D.read v _ (g (D.point v ((D.inputs v).attach.map fun u => val g s u.1))) else s v
termination_by D.rank v
decreasing_by exact D.below v u.1 u.2
/-- The owner's values of the nodes in A. -/
def look (s : V → Val) (A : Finset V) : Prog Q R (View V Val) :=
  A.toList.foldr (fun v w => do let y ← D.value s v; let w ← w; pure (Function.update w v (some y))) (pure fun _ => none)
/-- Whoever holds the nodes of A can hash the nodes of W in turn. -/
def Derives (A W : Finset V) : Prop := ∀ v ∈ W, D.hashed v ∧ ∀ u ∈ D.inputs v, u ∈ A ∪ W
/-- Hashes each node of W once, in the order of rank, from the values in w. -/
def compute (W : Finset V) (w : View V Val) : Prog Q R (View V Val) :=
  (W.toList.mergeSort fun a b => D.rank a ≤ D.rank b).foldlM
    (fun w v => (fun y => Function.update w v (some y)) <$> D.hash v ((D.inputs v).filterMap w)) w
end Dag

/-- A key with slots ι. pub is the public key. For slot i, proof i is sent, the verifier hashes redo i, and the output reads
the public nodes and reads i. -/
structure HashGraph (V Val ι : Type) {Q : Type} (R : Q → Type) extends Dag V Val R where
  (pub : Finset V) (proof redo reads : ι → Finset V)
namespace HashGraph
variable (G : HashGraph V Val ι R)
/-- The verifier of slot i hashes u on the way to r. A public input is a constant. -/
def Leads (i : ι) : (r u : V) → Prop :=
  Relation.ReflTransGen fun a b => a ∈ G.redo i ∧ b ∈ G.redo i ∧ b ∉ G.pub ∧ b ∈ G.inputs a
/-- A proof node that feeds a comparison with a public node. -/
def Checked (i : ι) (v : V) : Prop := v ∈ G.proof i ∧ ∃ r ∈ G.pub ∩ G.redo i, ∃ u, G.Leads i r u ∧ v ∈ G.inputs u
/-- The verifier can do its work, a node that it hashes is not sent, and the output reads checked nodes only. -/
def Valid : Prop :=
  ∀ i, G.Derives (G.pub ∪ G.proof i) (G.redo i) ∧ Disjoint (G.proof i) (G.redo i) ∧ ∀ v ∈ G.reads i, G.Checked i v
/-- The public nodes that some verifier compares. -/
def roots : Finset V := G.pub.filter fun r => ∃ i, r ∈ G.redo i
/-- At most P public nodes are compared, a proof has at most k nodes, and a verifier hashes at most T. Public nodes that are
only inputs, such as a salt, do not count, so any key of P nodes meets the first clause. -/
def Sized (P k T : ℕ) : Prop :=
  G.roots.card ≤ P ∧ ∀ i, (G.proof i).card ≤ k ∧ (G.redo i).card ≤ T
/-- The same key, with slot a served by slot f a of G. -/
def comap {κ : Type} (f : κ → ι) : HashGraph V Val κ R :=
  { G with proof := G.proof ∘ f, redo := G.redo ∘ f, reads := G.reads ∘ f }
/-- n such keys, read as one key. -/
def copies (n : ℕ) : HashGraph (Fin n × V) Val (Fin n × ι) R where
  hashed v := G.hashed v.2
  inputs v := (G.inputs v.2).map (v.1, ·)
  point v := G.point v.2
  read v := G.read v.2
  rank v := G.rank v.2
  below v _ m := let ⟨u, m, e⟩ := List.mem_map.1 m; e ▸ G.below v.2 u m
  pub := Finset.univ ×ˢ G.pub
  proof i := {i.1} ×ˢ G.proof i.2
  redo i := {i.1} ×ˢ G.redo i.2
  reads i := {i.1} ×ˢ G.reads i.2

variable {In Out : Type} (slot : In → ι) (out : In → View V Val → Prog Q R Out)
/-- Hashes redo, compares with the key, and computes the output from public and checked nodes. -/
def verify (pk : View V Val) (x : In) (π : View V Val) : Prog Q R (Option Out) := do
  let w ← G.compute (G.redo (slot x)) (pk.merge (π.only (G.proof (slot x))))
  if (∀ v ∈ G.proof (slot x), π v ≠ none) ∧ ∀ r ∈ G.pub ∩ G.redo (slot x), w r = pk r then
    some <$> out x (w.only (G.pub ∪ G.reads (slot x))) else pure none
/-- The graph as a VRF. The secrets have any joint law μ, an input x belongs to slot x, and out is any program. -/
@[reducible] def scheme (μ : PMF (V → Val)) : Scheme Q R where
  PK := View V Val
  SK := V → Val
  In := In
  Out := Out
  Proof := View V Val
  Aux := Unit
  Leak := Unit
  keygen := do let s ← sample μ; pure (← G.look s G.pub, s)
  eval _ s x := do some <$> out x (← G.look s (G.pub ∪ G.reads (slot x)))
  prove _ s x _ := (fun π => ((some π, ()), s)) <$> G.look s (G.proof (slot x))
  verify := G.verify slot out
/-- The graph under other acts: act a shows the nodes shown a, and opens the slots that it exposes. -/
@[reducible] def system (μ : PMF (V → Val)) {A : Type} (key : Finset V) (shown : A → Finset V) (exposes : A → ι → Prop) :
    System Q R where
  Pub := View V Val
  σ := V → Val
  Entry := In
  Out := Out
  Act := A
  Ans _ := View V Val
  start := do let s ← sample μ; pure (← G.look s key, s)
  output _ x s := do some <$> out x (← G.look s (G.pub ∪ G.reads (slot x)))
  act _ a s := (·, s) <$> G.look s (shown a)
  done _ _ := true
  opens l x := ∃ a, (a, true) ∈ l ∧ exposes a (slot x)

/-- A prover that stores at most S fixed nodes, the public ones included, and hashes at most U nodes for a proof. -/
structure Prover (S U : ℕ) where
  (store : Finset V) (work : ι → Finset V) (few : store.card ≤ S) (pub : G.pub ⊆ store)
  makes : ∀ i, G.Derives store (work i) ∧ G.proof i ⊆ store ∪ work i ∧ (work i).card ≤ U
/-- Key generation draws or hashes the nodes of made: the public ones, and the inputs of each node that it hashes. -/
def Generates (made : Finset V) : Prop := G.pub ⊆ made ∧ ∀ v ∈ made, G.hashed v → ∀ u ∈ G.inputs v, u ∈ made
end HashGraph
/-- The owner's state at each time t, from which any proof from slot t on takes at most U hashes. -/
structure HashGraph.States {N : ℕ} (G : HashGraph V Val (Fin N) R) (U : ℕ) where
  (state : Fin N → Finset V) (work : Fin N → Fin N → Finset V)
  makes : ∀ t j, t ≤ j →
    G.Derives (G.pub ∪ state t) (work t j) ∧ G.proof j ⊆ G.pub ∪ state t ∪ work t j ∧ (work t j).card ≤ U
end Vrf.Hash.Graph
