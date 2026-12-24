import Mathlib
import Shared.Complexity.Definitions.Classes

/-!
# Definitions

Monotone circuits, bipartite graphs, span programs and rectangle-dags. Perfect matchings, degrees, connected components
and cliques are those of Mathlib. Turing machines and logarithmic space are those of the shared library.

An input of a circuit or of a span program is given as the set of the variables that have the value 1. So if the variables
are the possible edges, an input is a graph.
-/

namespace MonotoneMatching

open Finset

/-! ## Monotone circuits -/

/-- An input gate, which reads a variable in `ι`, or an AND or OR of any set of gates in `G`. The AND and the OR of no gates
are the constants 1 and 0. -/
inductive Gate (ι G : Type)
  | input (i : ι)
  | and (children : Set G)
  | or (children : Set G)

/-- The gates that feed a gate. -/
def Gate.children {ι G : Type} : Gate ι G → Set G
  | .input _ => ∅
  | .and s | .or s => s

/-- A monotone circuit with variables in `ι`. Its size is the number of its gates, with the input gates included. -/
structure MonotoneCircuit (ι : Type) where
  size : ℕ
  gate : Fin size → Gate ι (Fin size)
  acyclic : ∀ g, ∀ g' ∈ (gate g).children, g' < g
  output : Fin size

namespace MonotoneCircuit
variable {ι : Type}

/-- `C.Fires X g` says that the gate `g` has the value 1 on the input `X`. -/
inductive Fires (C : MonotoneCircuit ι) (X : Set ι) : Fin C.size → Prop
  | input {g i} : C.gate g = .input i → i ∈ X → Fires C X g
  | and {g s} : C.gate g = .and s → (∀ g' ∈ s, Fires C X g') → Fires C X g
  | or {g s g'} : C.gate g = .or s → g' ∈ s → Fires C X g' → Fires C X g

/-- The output gate has the value 1. -/
def Accepts (C : MonotoneCircuit ι) (X : Set ι) : Prop := C.Fires X C.output

/-- The circuit decides the property `P`. -/
def Decides (C : MonotoneCircuit ι) (P : Set ι → Prop) : Prop := ∀ X, C.Accepts X ↔ P X

/-- The circuit decides the property `P` for the subsets of `Γ`. -/
def DecidesWithin (C : MonotoneCircuit ι) (Γ : Set ι) (P : Set ι → Prop) : Prop := ∀ X ⊆ Γ, (C.Accepts X ↔ P X)

/-- The circuit, whose variables are the pairs of vertices, decides whether a graph has a clique of `k` vertices. -/
def DecidesClique {V : Type} (C : MonotoneCircuit (Sym2 V)) (k : ℕ) : Prop :=
  ∀ G : SimpleGraph V, C.Accepts G.edgeSet ↔ ∃ s, G.IsNClique k s

end MonotoneCircuit

/-- Every monotone circuit that performs the `n`-th task has size `2 ^ Ω(n)`. -/
def NeedsExponentialSize {ι : ℕ → Type} (Task : ∀ n, MonotoneCircuit (ι n) → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ C, Task n C → (2 : ℝ) ^ (c * n) ≤ C.size

/-! ## Monotone span programs -/

/-- A monotone span program over `F` consists of `size` vectors, each labeled by a variable, and a nonzero target. -/
structure SpanProgram (F ι : Type) [Field F] where
  (size dim : ℕ)
  vector : Fin size → Fin dim → F
  label : Fin size → ι
  target : Fin dim → F
  target_ne_zero : target ≠ 0

/-- The target lies in the span of the vectors whose labels have the value 1. -/
def SpanProgram.Accepts {F ι : Type} [Field F] (S : SpanProgram F ι) (X : Set ι) : Prop :=
  S.target ∈ Submodule.span F (S.vector '' {r | S.label r ∈ X})

/-! ## Bipartite graphs -/

/-- A bipartite graph whose two sides are copies of `V`. The edge `(u, w)` joins `u` on the left to `w` on the right. -/
abbrev BipartiteGraph (V : Type) := Set (V × V)

section
variable {V : Type}

/-- The same graph, on the disjoint union of its two sides. -/
def toSimpleGraph (X : BipartiteGraph V) : SimpleGraph (V ⊕ V) := .fromEdgeSet ((fun e => s(.inl e.1, .inr e.2)) '' X)

/-- The graph has a perfect matching. -/
def HasPerfectMatching (X : BipartiteGraph V) : Prop := ∃ M : (toSimpleGraph X).Subgraph, M.IsPerfectMatching

/-- The whole graph is a perfect matching. -/
def IsPerfectMatching (M : BipartiteGraph V) : Prop := (⊤ : (toSimpleGraph M).Subgraph).IsPerfectMatching

open Classical in
/-- Every vertex, on either side, has at most `Δ` neighbors. -/
def DegreeAtMost [Fintype V] (Γ : BipartiteGraph V) (Δ : ℕ) : Prop := (toSimpleGraph Γ).maxDegree ≤ Δ

/-- Every connected component has an even number of vertices. -/
def AllComponentsEven [Finite V] (X : BipartiteGraph V) : Prop := ∀ K : (toSimpleGraph X).ConnectedComponent, Even K.supp.ncard

/-- Some union of connected components has exactly one more vertex on the right than on the left. Its left vertices are `L`
and its right vertices are `R`. -/
def HasSurplus (X : BipartiteGraph V) : Prop := ∃ L R : Finset V, (∀ e ∈ X, e.1 ∈ L ↔ e.2 ∈ R) ∧ #R = #L + 1

/-- The circuit accepts the perfect matchings of `Γ`, and rejects the subgraphs of `Γ` that have a surplus. -/
def MonotoneCircuit.Separates (C : MonotoneCircuit (V × V)) (Γ : BipartiteGraph V) : Prop :=
  (∀ M ⊆ Γ, IsPerfectMatching M → C.Accepts M) ∧ ∀ X ⊆ Γ, HasSurplus X → ¬C.Accepts X

/-- The all-ones vector lies in the span, over `F`, of the vectors `e_u + e_w` for the edges `uw`. The coordinates are the
vertices of both sides. -/
def SpansOnes (F : Type) [Field F] [DecidableEq V] (X : BipartiteGraph V) : Prop :=
  (1 : V ⊕ V → F) ∈ Submodule.span F ((fun e => Pi.single (.inl e.1) 1 + Pi.single (.inr e.2) 1) '' X)

end

/-! ## Logarithmic space -/

open Classical in
/-- The `n²` bits of the adjacency matrix, row by row. -/
noncomputable def adjacencyBits {n : ℕ} (X : BipartiteGraph (Fin n)) : List Bool :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun w => decide ((u, w) ∈ X)

/-- The graphs `Γ n` have maximum degree at most three. A Turing machine that is given `n` in unary writes down `Γ n`, using
`O(log n)` cells of its work tapes. -/
structure IsExplicitSubcubic (Γ : ∀ n, BipartiteGraph (Fin n)) : Prop where
  degree : ∀ n, DegreeAtMost (Γ n) 3
  logSpace : Complexity.LogSpace fun n : ℕ => adjacencyBits (Γ n)

/-- The adjacency matrices of the bipartite graphs that have a property. -/
def graphLanguage (P : ∀ n, BipartiteGraph (Fin n) → Prop) : Complexity.Lang :=
  {x | ∃ n X, x = adjacencyBits X ∧ P n X}

/-! ## Rectangle-dags and the gadget -/

/-- A rectangle-dag for the problem of finding, on the input `(x, y)`, some `o` with `Solves x y o`. The node `g` is labeled by
the rectangle `rows g × columns g`. -/
structure RectangleDag {U W O : Type} (Solves : U → W → O → Prop) where
  size : ℕ
  children : Fin size → Finset (Fin size)
  acyclic : ∀ g, ∀ g' ∈ children g, g' < g
  outdegree : ∀ g, #(children g) ≤ 2
  rows : Fin size → Set U
  columns : Fin size → Set W
  /-- Some node, the root, is labeled by all inputs. -/
  root : ∃ g, rows g = Set.univ ∧ columns g = Set.univ
  /-- The rectangle of an inner node is covered by those of its children. -/
  covered : ∀ g, children g ≠ ∅ → ∀ x ∈ rows g, ∀ y ∈ columns g, ∃ g' ∈ children g, x ∈ rows g' ∧ y ∈ columns g'
  /-- The inputs in the rectangle of a leaf have a common solution. -/
  leaf : ∀ g, children g = ∅ → ∃ o, ∀ x ∈ rows g, ∀ y ∈ columns g, Solves x y o

/-- What one side holds of a gadget: a table of `J` bits, and a position in the table of the other side. -/
structure Share (J : ℕ) where
  table : Fin J → Bool
  position : Fin J

/-- The gadget adds the two true entries. -/
def gadget {J : ℕ} (x y : Share J) : Bool := x.table y.position ^^ y.table x.position

end MonotoneMatching
