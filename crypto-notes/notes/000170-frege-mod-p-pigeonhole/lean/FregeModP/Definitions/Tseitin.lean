import Mathlib
import Shared.Algebra.Graphs.MultigraphDefs
import Shared.ProofSystems.CNF
/-!
# Tseitin formulas modulo q, and grids (Section 12.2)

A `Multigraph V E` gives each edge two `ends`, a `tail` and a `head`, so it comes with an orientation. The paper's
graphs are simple, but loops and parallel edges do no harm.
-/
noncomputable section
namespace FregeModP
open ProofSystems Finset Classical
variable {V W E : Type} {q w : ℕ}

/-- The paper's ∂y(z): the flow that leaves `z`, minus the flow that enters it. -/
def outflow [Fintype E] (G : Multigraph V E) (y : E → ZMod q) (z : V) : ZMod q :=
  ∑ e with G.tail e = z, y e - ∑ e with G.head e = z, y e

/-- `Φ` is a Tseitin formula modulo `q` on `G`. Each edge has `w` variables, which hold the `code` of its flow. The
clauses of a vertex mention only the edges at that vertex, and say that these carry a flow with the prescribed
outflow. The prescribed values, or charges, have a nonzero sum. -/
def IsTseitin [Fintype V] [Fintype E] (q : ℕ) (G : Multigraph V E) (Φ : CNF (E × Fin w)) : Prop :=
  ∃ (code : ZMod q ↪ (Fin w → Bool)) (charge : V → ZMod q) (clauses : V → CNF (E × Fin w)),
    ∑ z, charge z ≠ 0 ∧
    (∀ C, C ∈ Φ ↔ ∃ z, C ∈ clauses z) ∧
    (∀ z, ∀ C ∈ clauses z, ∀ l ∈ C, z ∈ G.ends l.1.1) ∧
    ∀ z x, (clauses z).Holds x ↔
      ∃ y : E → ZMod q, (∀ e, z ∈ G.ends e → ∀ i, x (e, i) = code (y e) i) ∧ outflow G y z = charge z

/-- The `N` by `N` grid is the Cartesian product of two paths on `N` vertices. -/
def grid (N : ℕ) : SimpleGraph (Fin N × Fin N) := .pathGraph N □ .pathGraph N

/-- `H` is a minor of `G`: its vertices stand for disjoint connected sets of vertices of `G`, with an edge between
the sets of adjacent vertices. -/
def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ branch : W → Set V,
    (∀ a, (G.induce (branch a)).Connected) ∧
    (∀ a b, a ≠ b → Disjoint (branch a) (branch b)) ∧
    ∀ a b, H.Adj a b → ∃ u ∈ branch a, ∃ v ∈ branch b, G.Adj u v

end FregeModP
