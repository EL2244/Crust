import DualDistance.Definitions
import LinearLength.Background.Hypergraph
import Shared.Algebra.Graphs.Multigraph

/-!
# The systems of note 000037 on dual distance, as hypergraphs

That note describes a system by its matrix of zeros and ones. Listing the variables of each row in order gives a
hypergraph, with the same degree and the same expansion.
-/

noncomputable section

namespace LinearLength.Hypergraph
open Finset
open DualDistance (System)

variable {k : ℕ} {S : System} (arity : S.HasArity k)

/-- The hypergraph of a system with `k` variables in each equation. -/
abbrev ofSystem : Hypergraph k where
  Edge := Fin S.M
  Unknown := Fin S.N
  unknown e := (S.vars e).orderEmbOfFin (arity e)
  distinct e := ((S.vars e).orderEmbOfFin (arity e)).injective

@[simp] theorem M_ofSystem : (ofSystem arity).M = S.M := Fintype.card_fin _

theorem N_ofSystem_le : (ofSystem arity).N ≤ S.N := (N_le_card _).trans_eq (Fintype.card_fin _)

theorem exists_unknown_ofSystem (e : Fin S.M) (v : Fin S.N) : (∃ i, (ofSystem arity).unknown e i = v) ↔ v ∈ S.vars e :=
  Set.ext_iff.1 ((S.vars e).range_orderEmbOfFin (arity e)) v

theorem edgesAt_ofSystem (v : Fin S.N) : (ofSystem arity).edgesAt v = S.star v := by
  ext e
  rw [mem_edgesAt, exists_unknown_ofSystem]
  simp [System.vars, System.star]

theorem degreeAtMost_ofSystem {D : ℕ} (stars : ∀ v, #(S.star v) ≤ D) : (ofSystem arity).DegreeAtMost D :=
  fun v => edgesAt_ofSystem arity v ▸ stars v

theorem expands_ofSystem {α R : ℝ} (expanding : S.Expanding R α) : (ofSystem arity).Expands α R := fun T small => by
  have same : (ofSystem arity).unknownsOf T = Bipartite.neighbors S.vars T := by
    ext v
    rw [mem_unknownsOf, Bipartite.mem_neighbors]
    exact exists_congr fun e => and_congr_right fun _ => exists_unknown_ofSystem arity e v
  exact same ▸ expanding T small

end LinearLength.Hypergraph
