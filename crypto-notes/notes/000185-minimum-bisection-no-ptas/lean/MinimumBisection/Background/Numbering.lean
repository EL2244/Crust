import MinimumBisection.Definitions
import Shared.Algebra.Graphs.Basic
import Shared.Complexity.PolyTime.Binary.Int

/-! # Numbering the vertices of a graph, so that an algorithm can write it down -/

noncomputable section

namespace MinimumBisection

open Complexity Finset

theorem isBisection_iff {G : Graph} {S : G.Cut} : S.IsBisection ↔ 2 * #S = G.n := by
  have := (card_add_card_compl S).trans (Fintype.card_fin _)
  rw [Graph.Cut.IsBisection]
  omega

theorem isProper_iff {G : Graph} {S : G.Cut} : S.IsProper ↔ 0 < #S * #Sᶜ := by simp [Graph.Cut.IsProper]

theorem sparsity_eq {G : Graph} (S : G.Cut) : S.sparsity = S.edges / (#S * #Sᶜ) := by
  classical
  rw [Graph.Cut.edges, SimpleGraph.cutSize_eq_card_interedges]
  rfl

namespace Graph

variable {V : Type} [Fintype V] [Coded V] {G : SimpleGraph V}

/-- The graph `G`, with its vertices numbered in the order of their codes. -/
def of (G : SimpleGraph V) : Graph := ⟨(allOf V).length, G.comap (allOf V).get⟩

theorem of_n : (of G).n = Fintype.card V := length_allOf.trans Nat.card_eq_fintype_card

open Classical in
/-- The vertex that has a given number. -/
def vertex (G : SimpleGraph V) : (of G).graph ≃g G :=
  .comap (nodup_allOf.getEquivOfForallMemList (allOf V) mem_allOf) G

theorem isCubic_of [G.LocallyFinite] (h : G.IsRegularOfDegree 3) : (of G).IsCubic := fun i => by
  classical
  exact ((vertex G).degree_eq i).symm.trans (h _)

/-- A cut of the numbered graph, as a set of the original vertices. -/
def Cut.vertices (S : (of G).Cut) : Finset V := (vertex G).toEquiv.finsetCongr S

theorem Cut.vertices_surjective : Function.Surjective (Cut.vertices (G := G)) := Equiv.surjective _

theorem Cut.card_eq (S : (of G).Cut) : #S = #S.vertices := (card_map _).symm

theorem Cut.card_compl_eq [DecidableEq V] (S : (of G).Cut) : #Sᶜ = #S.verticesᶜ := by
  rw [card_compl, card_compl, ← S.card_eq, (vertex G).card_eq]

theorem Cut.edges_eq (S : (of G).Cut) : S.edges = G.cutSize S.vertices :=
  card_equiv ((vertex G).toEquiv.prodCongr (vertex G).toEquiv) <| by
    simp [SimpleGraph.mem_interedges_iff, Cut.vertices, (vertex G).map_rel_iff', -RelIso.coe_fn_toEquiv]

end Graph

variable {I : Type} {e : I → Tree}

open Classical in
theorem ptime_graph {G : I → Graph} (hn : PTime e fun a => (G a).n)
    (adj : PTime e fun a v w => decide ((G a).graph.Adj v w)) : PTime e G := PTree.node hn adj

@[ptime] theorem ptime_n {G : I → Graph} (h : PTime e G) : PTime e fun a => (G a).n := PTree.fst h

open Classical in
@[ptime] theorem pdec_adj {G : I → Graph} {v w : ∀ a, Fin (G a).n} (h : PTime e G) (hv : PTime e v) (hw : PTime e w) :
    PDec e fun a => (G a).graph.Adj (v a) (w a) :=
  have matrix : PTime e fun a v w => decide ((G a).graph.Adj v w) := PTree.snd h
  PTime.app _ w (PTime.app _ v matrix hv) hw

/-- A graph is computed in polynomial time if its vertices can be listed and adjacency can be decided. -/
theorem ptime_of {V : I → Type} [∀ a, Fintype (V a)] [∀ a, Coded (V a)] {G : ∀ a, SimpleGraph (V a)} (hV : Listed e V)
    (adj : PDec (ext e fun a => V a × V a) fun p => (G p.1).Adj p.2.1 p.2.2) : PTime e fun a => Graph.of (G a) := by
  classical
  obtain ⟨M, hM, eq⟩ : ∃ M : ∀ a, V a × V a → Bool, PTime e M ∧ ∀ a p, decide ((G a).Adj p.1 p.2) = M a p :=
    ⟨fun a p => decide ((G a).Adj p.1 p.2), .lam (hV.prod hV) adj, fun _ _ => rfl⟩
  have matrix : PTime e fun a i j => M a ((allOf (V a)).get i, (allOf (V a)).get j) := by ptime
  exact ptime_graph (PTime.length hV) (matrix.congr fun a => funext₂ fun _ _ => eq a (_, _))

end MinimumBisection
