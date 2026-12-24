import Mathlib
import Shared.ProofSystems.Tseitin

/-!
# The lifted Tseitin formula (Section 3.1 of the paper)

The Tseitin formula of a graph has a bit on each edge, and says that the bits at each vertex add up to its charge.
Lifting hides each bit in a table. The edges at the vertex `u` are `G.cut {u}`.

An address is a string of `t` bits. The paper reads it as a triple in `[K] × [L] × [L]`, so that `t = lg K + 2 lg L`,
but the formula depends only on `t`.
-/

noncomputable section

namespace LSLowerBound
open ProofSystems

/-- A position in a table. -/
abbrev Address (t : ℕ) := Fin t → Bool

/-- Each edge has a table, and a pointer that consists of an address and one more bit. The hidden bit of the edge is the
sum of that bit and the addressed entry. -/
inductive Var (E : Type) (t : ℕ)
  | address (e : E) (i : Fin t)
  | bit (e : E)
  | entry (e : E) (a : Address t)
deriving DecidableEq

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

/-- The clause "it is not the case that the pointer of `e` is `(a, r)` and the entry that it addresses is `y`". -/
def differsFrom {t : ℕ} (e : E) : Address t × Bool × Bool → Clause (Var E t)
  | (a, r, y) => (.bit e, !r) :: (.entry e a, !y) :: List.ofFn fun i => (.address e i, !a i)

/-- The ways to violate the vertex `u`, by choosing a pointer and the addressed entry for each of its edges. -/
def violations (G : Multigraph V E) (charge : V → ZMod 2) (t : ℕ) (u : V) :
    Finset (G.cut {u} → Address t × Bool × Bool) :=
  {p | ∑ e, (((p e).2.1 ^^ (p e).2.2).toNat : ZMod 2) ≠ charge u}

/-- The formula `Φₙ` (Definition 3.1): one clause excludes each way to violate a vertex. -/
def liftedTseitin (G : Multigraph V E) (charge : V → ZMod 2) (t : ℕ) : CNF (Var E t) :=
  Finset.univ.toList.flatMap fun u => (violations G charge t u).toList.map fun p =>
    Finset.univ.toList.flatMap fun e : G.cut {u} => differsFrom e.1 (p e)

/-- The setting of the lower bounds. The graph is `d`-regular and has edge expansion `h`, and both its number of
vertices and the length `t` of an address are at least a constant times `d / h`. Condition (3.1) of the paper implies the
bound on `t`: see `Setting.of_blocks`. -/
structure Setting (G : Multigraph V E) (d : ℕ) (h : ℝ) (t : ℕ) : Prop where
  expansion_pos : 0 < h
  /-- This is automatic unless the graph has at most one vertex. -/
  expansion_le : h ≤ d
  regular : G.IsRegularOfDegree d
  expands : G.IsEdgeExpander h
  many_vertices : 10 ^ 8 * (d / h) ≤ Fintype.card V
  long_addresses : 6 * 10 ^ 15 * (d / h) ≤ t

end LSLowerBound
