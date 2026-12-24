import Mathlib
import Shared.Algebra.Graphs.Defs
import Shared.Complexity.Definitions.Classes
import Shared.Complexity.Definitions.Satisfiability

/-!
# Cut problems and approximation schemes

Simple graphs, with their degrees and edge densities, are Mathlib's. The number `G.cutSize S` of edges that leave a set of
vertices, Boolean circuits, polynomial time on Turing machines and the classes P and NP are those of the shared library.
-/

noncomputable section

namespace MinimumBisection

open Complexity Finset

/-- A Boolean circuit with any number of inputs and one output. The satisfiable ones form the set `CircuitSAT`. -/
abbrev BooleanCircuit : Type := Σ n, Netlist (Fin n) Unit

/-- A simple unweighted graph on the vertices `0, …, n - 1`. -/
structure Graph where
  n : ℕ
  graph : SimpleGraph (Fin n)

open Classical in
/-- A graph is written as its number of vertices and its adjacency matrix. -/
instance : Coded Graph :=
  .comap (fun G => (⟨G.n, fun v w => decide (G.graph.Adj v w)⟩ : Σ n, Fin n → Fin n → Bool)) <| by
    rintro ⟨n, G⟩ ⟨n', G'⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    congr
    ext v w
    exact decide_eq_decide.1 (congrFun (congrFun (eq_of_heq h) v) w)

namespace Graph

/-- A partition of the vertices in two, given by one of its sides. -/
abbrev Cut (G : Graph) : Type := Finset (Fin G.n)

variable {G : Graph} (S : G.Cut)

/-- The number of edges between the two sides. -/
def Cut.edges : ℕ := G.graph.cutSize S

/-- The two sides have the same size. -/
def Cut.IsBisection : Prop := #S = #Sᶜ

/-- Neither side is empty. -/
def Cut.IsProper : Prop := S.Nonempty ∧ Sᶜ.Nonempty

open Classical in
/-- The number of cut edges divided by the product of the sizes of the sides. -/
def Cut.sparsity : ℚ := G.graph.edgeDensity S Sᶜ

open Classical in
/-- Every vertex has exactly three neighbors. -/
def IsCubic (G : Graph) : Prop := G.graph.IsRegularOfDegree 3

end Graph

/-- The problem of finding, in a given graph, a feasible cut of the least cost. -/
structure CutProblem where
  Feasible : ∀ G : Graph, G.Cut → Prop
  cost : ∀ G : Graph, G.Cut → ℝ

/-- Minimum Bisection. -/
def minimumBisection : CutProblem where
  Feasible _ S := S.IsBisection
  cost _ S := S.edges

/-- Minimum Bisection on 3-regular graphs. -/
def cubicBisection : CutProblem where
  Feasible G S := G.IsCubic ∧ S.IsBisection
  cost _ S := S.edges

/-- Uniform Sparsest Cut. -/
def sparsestCut : CutProblem where
  Feasible _ S := S.IsProper
  cost _ S := S.sparsity

/-- A deterministic polynomial-time algorithm finds a feasible cut that costs at most `ρ` times as much as any other.
Nothing is asked of its output on a graph that has no feasible cut. -/
def CutProblem.ApproximableWithin (p : CutProblem) (ρ : ℝ) : Prop :=
  ∃ A : ∀ G : Graph, G.Cut, PolyTime A ∧
    ∀ G S, p.Feasible G S → p.Feasible G (A G) ∧ p.cost G (A G) ≤ ρ * p.cost G S

/-- An approximation scheme is a polynomial-time algorithm with factor `1 + ε` for every `ε > 0`. The algorithm and the
polynomial may depend on `ε` in any way. -/
def CutProblem.HasScheme (p : CutProblem) : Prop := ∀ ε > 0, p.ApproximableWithin (1 + ε)

end MinimumBisection
