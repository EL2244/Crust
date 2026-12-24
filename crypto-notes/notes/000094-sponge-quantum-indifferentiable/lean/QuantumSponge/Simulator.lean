import QuantumSponge.Iteration
import QuantumSponge.Worlds.Reading
import QuantumSponge.Definitions.Model
import Shared.Quantum.Definitions.CompressedOracle

/-! # The simulator that forgets (Definition 8.1)

It gives the path `p` a state whose outer part is the oracle's value `f p` and whose inner part it keeps in a compressed
oracle `g`. To answer a query, it searches `g` for the inner part of the query. The address at which it finds it is a whole path,
and the answer comes from the cell of a child of that path or, for an inverse query, of its parent. All other queries go to
a private compressed copy of the primitive. -/

noncomputable section
namespace QuantumSponge
open Matrix Shared.Quantum
open scoped Kronecker
variable {Φ Z M Ω X G A : Type}

namespace Iteration
variable (C : Iteration M Ω X G)

/-- The inner part of a query point. -/
def sought : Ω ⊕ X → G := Sum.elim C.innerOfInput C.inner

/-- A forward query that extends the empty path. -/
def Initial (z : Ω ⊕ X) : Prop := z.isLeft ∧ C.sought z = C.inner C.iv

/-- If the search finds `p`, the answer may come from the cell of `p'`. -/
def Near (z : Ω ⊕ X) (p p' : List M) : Prop := ∃ m, if z.isLeft then p' = p ++ [m] else p = p' ++ [m]

open Classical in
/-- The search finds `p` if no other path holds the inner part. It ignores the cells from which the answer may come, so
that answering does not change its result. -/
def Finds (z : Ω ⊕ X) (g : List M → Option G) (p : List M) : Prop :=
  if C.Initial z then p = [] else g p = some (C.sought z) ∧ ∀ p', g p' = some (C.sought z) → p' = p ∨ Near z p p'

open Classical in
def search (z : Ω ⊕ X) (g : List M → Option G) : Option (List M) := if h : ∃ p, C.Finds z g p then some h.choose else none

/-- The query `z` asks for the entry that leads from `edge.1` by the block `edge.2`, given that `p` has the state `s`. -/
def Follows (paths : Set (List M)) (z : Ω ⊕ X) (p : List M) (s : X) (edge : List M × M) : Prop :=
  match z with
  | .inl x => edge.1 = p ∧ C.input s edge.2 = x ∧ p ++ [edge.2] ∈ paths
  | .inr w => edge.1 ++ [edge.2] = p ∧ s = w

open Classical in
def edgeAt (paths : Set (List M)) (z : Ω ⊕ X) (p : List M) (s : X) : Option (List M × M) :=
  if h : ∃ edge, C.Follows paths z p s edge then some h.choose else none

/-- The edge of the tree for which the simulator takes the query to ask, or `none` if it goes to the private copy. -/
def route (paths : Set (List M)) (z : Ω ⊕ X) (f : List M → X) (g : List M → Option G) : Option (List M × M) :=
  (C.search z g).bind fun p => C.edgeAt paths z p (C.stateAt p (f p) (C.sought z))

/-- The end of the edge from whose state the answer comes. -/
def source (z : Ω ⊕ X) (edge : List M × M) : List M := if z.isLeft then edge.1 ++ [edge.2] else edge.1

/-- The answer, if the source has the state `s`. -/
def reply (back : Ω → X) (z : Ω ⊕ X) (edge : List M × M) (s : X) : X := if z.isLeft then s else back (C.input s edge.2)

end Iteration

namespace Setting
variable (S : Setting Φ Z M Ω X G) [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
  [Fintype G] [DecidableEq G] [Inhabited G]

/-- The simulator's memory: a compressed inner part for each path, and the private database. -/
abbrev Memory : Type := (S.paths → Option G) × Finset (Ω × X)

/-- The route of the query `z` with the oracle `f`. -/
def routeOf (z : Z) (f : S.paths → X) (μ : S.Memory) : Option (List M × M) :=
  S.route S.paths (S.prim.point z) (S.extend S.iv f) (S.extend none μ.1)

/-- Decompresses the cell of `p`. The empty path has no cell. -/
def openCell (p : List M) : Op (S.paths → Option G) := if h : p ∈ S.paths then onCell ⟨p, h⟩ (compression G) else 1

/-- Decompresses the place from which the answer comes on a given route. -/
def unpackOn (z : Z) : Option (List M × M) → Op S.Memory
  | none => 1 ⊗ₖ S.prim.compress z
  | some edge => S.openCell (Iteration.source (S.prim.point z) edge) ⊗ₖ 1

/-- The answer on a given route, read from the decompressed memory. -/
def answerOn (z : Z) (f : S.paths → X) (μ : S.Memory) : Option (List M × M) → Option X
  | none => S.prim.lookup z μ.2
  | some edge =>
    let p := Iteration.source (S.prim.point z) edge
    some (S.reply S.prim.back (S.prim.point z) edge (S.stateAt p (S.extend S.iv f p) ((S.extend none μ.1 p).getD default)))

/-- How the simulator answers `z`. The caller receives the part `shown a` of an answer `a`, which is usually all of it. -/
def reading [Zero A] (shown : X → A) (f : S.paths → X) (z : Z) : Reading S.Memory A where
  unpack := switch (S.routeOf z f) (S.unpackOn z)
  value μ := (S.answerOn z f μ (S.routeOf z f μ)).elim 0 shown

/-- The simulator, as a party with the oracle `f`. -/
@[reducible] def simulator [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A] [AddCommGroup A] (shown : X → A) :
    Party (S.paths → X) (Z × A) :=
  .fixed ((fun _ => none, ∅) : S.Memory) fun f _ => Reading.query (S.reading shown f)

end Setting

end QuantumSponge
