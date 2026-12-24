import CliqueToHypergraph.Clique.Rich

/-!
# The planted table

The reduction aims at a table that has an independent sign for each tuple of vertices, biased on the tuples inside a
hidden set and fair elsewhere (Section 2). A solver for tensor PCA and a solver for hypergraphs both give a solver for
tables, which has only to find a set that is rich for the hidden one.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

/-- Each tuple of `d` vertices receives an independent sign, of mean `θ` inside `S` and of mean 0 elsewhere. -/
def plantedTable {n : ℕ} (d : ℕ) (θ : ℝ) (S : Finset (Fin n)) : Law (Tensor d n Bool) :=
  planted θ fun I => ∀ l, I l ∈ S

/-- With probability `p`, a circuit with `W` gates for each output finds a very rich set in a planted table. -/
def TableSolvable (d n s : ℕ) (θ : ℝ) (W : ℕ) (p : ℝ) : Prop :=
  ∃ solve : Tensor d n Bool → Fin n → Bool, LocalCirc solve W ∧
    p ≤ (uniformSubset n s).ex fun S => (plantedTable d θ S).pr fun x => Rich (√(√n)) S (marked (solve x))

theorem TableSolvable.mono {d n s W W' : ℕ} {θ p : ℝ} (h : TableSolvable d n s θ W p) (le : W ≤ W') :
    TableSolvable d n s θ W' p :=
  h.imp fun _ ⟨small, often⟩ => ⟨small.mono le, often⟩

theorem TableSolvable.le_one {d n s W : ℕ} {θ p : ℝ} (h : TableSolvable d n s θ W p) : p ≤ 1 :=
  h.choose_spec.2.trans (Law.ex_le_const _ fun _ => Law.pr_le_one _ _)

/-- The sets of vertices that tuples of length `d` consist of. -/
abbrev Support (d n : ℕ) := {S : Finset (Fin n) // ∃ I : Fin d → Fin n, univ.image I = S}

/-- The number of extra vertices in an entry of the forged table. -/
abbrev extra (d : ℕ) : ℕ := 4 * d + 4

/-- The forged table has a higher order than the solver needs (Section 2.3). An entry belongs to a set of at most `d` of
the solver's vertices, together with one vertex from each of some extra parts. -/
abbrev Entry (d n : ℕ) := Support d n × (Fin (extra d) → Fin n)

end CliqueToHypergraph
