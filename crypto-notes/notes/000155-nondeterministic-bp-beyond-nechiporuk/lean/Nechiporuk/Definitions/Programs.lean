import Mathlib

/-!
# The models

Definitions 4.1, 4.2 and 7.2 of the paper. The input variables are indexed by a type `ι`. Our graphs are directed, unlike
Mathlib's `Graph`.
-/

noncomputable section

namespace Nechiporuk

/-! ## Graphs and paths -/

/-- A finite directed graph, possibly with parallel edges, with a source and a sink. The paper also asks that these two
are distinct, and that no edge enters the source or leaves the sink. That costs two unlabelled edges, and changes no size. -/
structure Graph where
  (Node Edge : Type)
  [finiteNodes : Fintype Node]
  [finiteEdges : Fintype Edge]
  (tail head : Edge → Node)
  (source sink : Node)

attribute [instance] Graph.finiteNodes Graph.finiteEdges

namespace Graph

/-- A graph is a quiver, in which the arrows from `u` to `v` are the edges with these ends. -/
instance quiver (G : Graph) : Quiver G.Node := ⟨fun u v => {e // G.tail e = u ∧ G.head e = v}⟩

/-- The walks from `u` to `v`. They may repeat nodes and edges. -/
abbrev Walk (G : Graph) (u v : G.Node) : Type := @Quiver.Path _ G.quiver u v

/-- Only the empty walk returns to where it began. -/
def Acyclic (G : Graph) : Prop := ∀ v (p : G.Walk v v), p = .nil

/-- The walks from the source to the sink. If `G` is acyclic, they are paths, and there are finitely many. -/
abbrev Path (G : Graph) : Type := G.Walk G.source G.sink

/-- The sum, over the paths from the source to the sink, of the product of the weights `w` of the edges. -/
def pathSum {R : Type} [CommSemiring R] (G : Graph) (w : G.Edge → R) : R :=
  ∑ᶠ p : G.Path, p.weight fun {u v : G.Node} (e : u ⟶ v) => w e.1

end Graph

/-! ## Networks, and nondeterministic and parity programs -/

variable {ι : Type}

/-- A Boolean function, as the property of an input that the value is 1. -/
abbrev BooleanFunction (ι : Type) := (ι → Bool) → Prop

/-- A label is absent (`none`), or is the literal "`x i = b`" (`some (i, b)`). -/
abbrev Label (ι : Type) := Option (ι × Bool)

/-- The label is absent, or is true at `x`. -/
def Consistent (x : ι → Bool) : Label ι → Prop
  | none => True
  | some (i, b) => x i = b

/-- A switching-and-rectifier network. It may have cycles. A *branching program* is an acyclic network. -/
structure Network (ι : Type) extends Graph where
  label : Edge → Label ι

namespace Network

/-- The number of labelled edges. -/
def size (G : Network ι) : ℕ := {e | G.label e ≠ none}.ncard

open Classical in
/-- The graph G_x, with all the nodes and with the edges that are consistent with `x`. -/
abbrev subgraph (G : Network ι) (x : ι → Bool) : Graph where
  Node := G.Node
  Edge := {e // Consistent x (G.label e)}
  tail e := G.tail e
  head e := G.head e
  source := G.source
  sink := G.sink

/-- There is an accepting path for `x`. -/
def Accepts (G : Network ι) (x : ι → Bool) : Prop := Nonempty (G.subgraph x).Path

/-- The number of accepting paths for `x`. It is used only where G_x is acyclic. -/
def pathCount (G : Network ι) (x : ι → Bool) : ℕ := Nat.card (G.subgraph x).Path

end Network

/-! ## Arithmetic programs and span programs -/

variable (K : Type) [Field K]

/-- An arithmetic branching program: an acyclic network with a weight on each edge. -/
structure ArithmeticProgram (ι : Type) extends Network ι where
  acyclic : toGraph.Acyclic
  weight : Edge → K

/-- P(x), the sum of the weights of the accepting paths for `x`. The program accepts if it is not zero. -/
def ArithmeticProgram.value {K : Type} [Field K] (P : ArithmeticProgram K ι) (x : ι → Bool) : K :=
  (P.subgraph x).pathSum fun e => P.weight e

/-- A span program: a target vector and finitely many other vectors, some of them labelled by literals. -/
structure SpanProgram (ι : Type) where
  (Coordinate Row : Type)
  [finiteRows : Fintype Row]
  target : Coordinate → K
  vector : Row → Coordinate → K
  label : Row → Label ι

attribute [instance] SpanProgram.finiteRows

/-- The number of labelled vectors. -/
def SpanProgram.size {K : Type} (P : SpanProgram K ι) : ℕ := {r | P.label r ≠ none}.ncard

/-- The target lies in the span of the vectors that are available at `x`. -/
def SpanProgram.Accepts {K : Type} [Field K] (P : SpanProgram K ι) (x : ι → Bool) : Prop :=
  P.target ∈ Submodule.span K (P.vector '' {r | Consistent x (P.label r)})

/-! ## The least size that a Boolean function needs

`sInf` is the least member of a set of numbers, and 0 if the set is empty. These sets are never empty: see
`LeastSizesAreAttained` among the statements. -/

/-- Networks, in which cycles are allowed. -/
def RS (f : BooleanFunction ι) : ℕ :=
  sInf {s | ∃ G : Network ι, (∀ x, G.Accepts x ↔ f x) ∧ G.size = s}

/-- Nondeterministic branching programs. -/
def NBP (f : BooleanFunction ι) : ℕ :=
  sInf {s | ∃ G : Network ι, G.Acyclic ∧ (∀ x, G.Accepts x ↔ f x) ∧ G.size = s}

/-- Parity branching programs. -/
def ParityBP (f : BooleanFunction ι) : ℕ :=
  sInf {s | ∃ G : Network ι, G.Acyclic ∧ (∀ x, Odd (G.pathCount x) ↔ f x) ∧ G.size = s}

/-- Arithmetic branching programs over `K`. -/
def AP (f : BooleanFunction ι) : ℕ :=
  sInf {s | ∃ P : ArithmeticProgram K ι, (∀ x, P.value x ≠ 0 ↔ f x) ∧ P.size = s}

/-- Span programs over `K`. -/
def SP (f : BooleanFunction ι) : ℕ :=
  sInf {s | ∃ P : SpanProgram K ι, (∀ x, P.Accepts x ↔ f x) ∧ P.size = s}

/-! ## Algebraic branching programs -/

/-- An algebraic branching program: an acyclic graph with an affine linear form on each edge. -/
structure AlgebraicProgram (ι : Type) extends Graph where
  acyclic : toGraph.Acyclic
  constant : Edge → K
  coefficient : Edge → ι →₀ K

namespace AlgebraicProgram

open MvPolynomial

variable {K}

/-- The label of an edge, as the polynomial c + Σ aᵢ Xᵢ. -/
def label (P : AlgebraicProgram K ι) (e : P.Edge) : MvPolynomial ι K := C (P.constant e) + sumSMulX (P.coefficient e)

/-- The polynomial that the program computes. -/
def polynomial (P : AlgebraicProgram K ι) : MvPolynomial ι K := P.pathSum P.label

/-- The number of pairs of an edge and a variable that has a non-zero coefficient in its label. -/
def occurrences (P : AlgebraicProgram K ι) : ℕ := ∑ e, (P.coefficient e).support.card

end AlgebraicProgram

end Nechiporuk
