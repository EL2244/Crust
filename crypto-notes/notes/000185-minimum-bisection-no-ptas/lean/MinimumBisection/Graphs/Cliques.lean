import MinimumBisection.Background.Numbering

/-!
# Cliques as weights

It is convenient to design a graph whose nodes have weights and may be joined by many parallel edges. To make it simple
and unweighted, we replace a node of weight `w` by a clique on `w` vertices and spread the parallel edges over different
pairs of vertices. A cut of the result either splits a clique, which is expensive, or is a cut of the weighted graph.

The paper does this inside each of its two constructions, and names particular vertices as the ends of the edges. Which
vertices they are does not matter.
-/

noncomputable section

namespace MinimumBisection

open Complexity Finset

/-- A graph with weights on its nodes, and with `edges c d` parallel edges from `c` to `d`. -/
structure WeightedGraph (C : Type) where
  weight : C → ℕ
  edges : C → C → ℕ

namespace WeightedGraph

variable {C : Type} (W : WeightedGraph C)

/-- The cliques have room for the parallel edges, and the edges between two nodes are all listed at the same end. -/
structure Fits : Prop where
  room : ∀ c d, W.edges c d ≤ W.weight c * W.weight d
  oneWay : ∀ c d, W.edges c d = 0 ∨ W.edges d c = 0

/-- The vertices of the cliques. -/
abbrev Vertex : Type := Σ c, Fin (W.weight c)

/-- Of the pairs of vertices in the cliques of `c` and `d`, the first `edges c d` are joined. -/
abbrev Joins (x y : W.Vertex) : Prop := y.2 + W.weight y.1 * x.2 < W.edges x.1 y.1

/-- The simple graph that stands for `W`. -/
def blowUp : SimpleGraph W.Vertex := .fromRel fun x y => x.1 = y.1 ∨ W.Joins x y

variable [Fintype C]

/-- The number of edges between the two sides. -/
def cut (side : C → ZMod 2) : ℕ := ∑ c, ∑ d, if side c ≠ side d then W.edges c d else 0

/-- The total weight on side `b`. -/
def size (side : C → ZMod 2) (b : ZMod 2) : ℕ := ∑ c, if side c = b then W.weight c else 0

theorem size_add_size (side : C → ZMod 2) : W.size side 0 + W.size side 1 = ∑ c, W.weight c := by
  rw [size, size, ← sum_add_distrib]
  exact sum_congr rfl fun c _ => by rcases F2.eq_zero_or_one (side c) with h | h <;> simp [h]

/-- The vertices of the cliques on side `b`. -/
def cliques (side : C → ZMod 2) (b : ZMod 2) : Finset W.Vertex := {x | side x.1 = b}

theorem card_cliques (side : C → ZMod 2) (b : ZMod 2) : #(W.cliques side b) = W.size side b := by
  rw [cliques, card_filter, Fintype.sum_sigma]
  exact sum_congr rfl fun c _ => by by_cases h : side c = b <;> simp [h]

variable {W}

omit [Fintype C] in
theorem Fits.sum_joins (h : W.Fits) (c d : C) : (∑ i, ∑ j, if W.Joins ⟨c, i⟩ ⟨d, j⟩ then 1 else 0) = W.edges c d := calc
  _ = ∑ l : Fin (W.weight c * W.weight d), if l < W.edges c d then 1 else 0 := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    rfl
  _ = _ := by rw [← card_filter, Fin.card_filter_val_lt, min_eq_right (h.room c d)]

theorem Fits.cutSize_cliques (h : W.Fits) (side : C → ZMod 2) (b : ZMod 2) :
    W.blowUp.cutSize (W.cliques side b) = W.cut side := by
  classical
  have between (c d : C) : (∑ i, ∑ j, if side c = b ∧ side d ≠ b ∧ W.blowUp.Adj ⟨c, i⟩ ⟨d, j⟩ then 1 else 0) =
      (if side c = b ∧ side d ≠ b then W.edges c d else 0) + if side c = b ∧ side d ≠ b then W.edges d c else 0 := by
    by_cases across : side c = b ∧ side d ≠ b
    · have ne : c ≠ d := fun eq => across.2 (eq ▸ across.1)
      rw [ite_eq_left across, ite_eq_left across, ← h.sum_joins c d, ← h.sum_joins d c,
        sum_comm (s := (univ : Finset (Fin (W.weight d))))]
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rcases h.oneWay c d with none | none <;> simp [blowUp, Joins, across.1, across.2, ne, ne.symm, none]
    · simp only [← and_assoc, across, false_and, ite_false, sum_const_zero, add_zero]
  calc _ = ∑ x, ∑ y, if side x.1 = b ∧ side y.1 ≠ b ∧ W.blowUp.Adj x y then 1 else 0 := by
        simp only [SimpleGraph.cutSize_eq_sum, cliques, compl_filter, sum_filter, ite_and, sum_ite_irrel, sum_const_zero]
    _ = ∑ c, ∑ d, ((if side c = b ∧ side d ≠ b then W.edges c d else 0) +
          if side c = b ∧ side d ≠ b then W.edges d c else 0) := by
        simp only [Fintype.sum_sigma, ← between]
        exact sum_congr rfl fun c _ => sum_comm
    _ = _ := by
        simp only [sum_add_distrib]
        rw [sum_comm (f := fun c d => if side c = b ∧ side d ≠ b then W.edges d c else 0)]
        simp only [← sum_add_distrib]
        refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
        rcases F2.eq_zero_or_one (side c) with hc | hc <;> rcases F2.eq_zero_or_one (side d) with hd | hd <;>
          rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [hc, hd]

/-- A cut that splits a clique on `w` vertices cuts at least `w - 1` edges. -/
theorem weight_le_of_split {T : Finset W.Vertex} {c : C} {i j : Fin (W.weight c)} (hi : ⟨c, i⟩ ∈ T) (hj : ⟨c, j⟩ ∉ T) :
    2 ≤ W.weight c ∧ W.weight c ≤ W.blowUp.cutSize T + 1 := by
  classical
  let inside : Finset (Fin (W.weight c)) := {i | ⟨c, i⟩ ∈ T}
  have crossing : #inside * #insideᶜ ≤ W.blowUp.cutSize T := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun p => (⟨c, p.1⟩, ⟨c, p.2⟩)) (fun p hp => ?_) fun p _ q _ eq => by
      simpa [Prod.ext_iff] using eq
    obtain ⟨one, other⟩ : ⟨c, p.1⟩ ∈ T ∧ ⟨c, p.2⟩ ∉ T := by simpa [inside] using hp
    have ne : p.1 ≠ p.2 := fun eq => other (eq ▸ one)
    rw [mem_coe, SimpleGraph.mem_interedges_iff]
    simp [blowUp, one, other, ne]
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt (card_pos.2 (⟨i, by simpa [inside]⟩ : inside.Nonempty))
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt (card_pos.2 (⟨j, by simpa [inside]⟩ : insideᶜ.Nonempty))
  have total := (card_add_card_compl inside).trans (Fintype.card_fin _)
  simp only [hs, ht, zero_add, Nat.succ_mul, Nat.mul_succ] at crossing total
  omega

variable [Coded C] (W)

/-- The simple graph that stands for `W`, with its vertices numbered. -/
abbrev toGraph : Graph := .of W.blowUp

theorem toGraph_n : W.toGraph.n = ∑ c, W.weight c := by simp [Graph.of_n]

/-- The cut `S` has as many edges as the cut `side` of the weighted graph, and sides of the same sizes. -/
structure Realizes (S : W.toGraph.Cut) (side : C → ZMod 2) : Prop where
  edges : S.edges = W.cut side
  sizes : ∃ b, #S = W.size side b ∧ #Sᶜ = W.size side (b + 1)

variable {W} {S : W.toGraph.Cut} {side : C → ZMod 2}

theorem Realizes.isBisection_iff (h : W.Realizes S side) : S.IsBisection ↔ W.size side 0 = W.size side 1 := by
  obtain ⟨b, one, other⟩ := h.sizes
  rw [Graph.Cut.IsBisection, one, other]
  rcases F2.eq_zero_or_one b with rfl | rfl
  exacts [.rfl, eq_comm]

theorem Realizes.card_mul (h : W.Realizes S side) : #S * #Sᶜ = W.size side 0 * W.size side 1 := by
  obtain ⟨b, one, other⟩ := h.sizes
  rw [one, other]
  rcases F2.eq_zero_or_one b with rfl | rfl
  exacts [rfl, mul_comm ..]

theorem Fits.realizes (h : W.Fits) {b : ZMod 2} (eq : S.vertices = W.cliques side b) : W.Realizes S side := by
  classical
  have other : (W.cliques side b)ᶜ = W.cliques side (b + 1) := by
    have bits : ∀ a b : ZMod 2, ¬a = b ↔ a = b + 1 := by decide
    simp only [cliques, compl_filter, bits]
  exact ⟨by rw [S.edges_eq, eq, h.cutSize_cliques], b, by rw [S.card_eq, eq, card_cliques],
    by rw [S.card_compl_eq, eq, other, card_cliques]⟩

/-- Every cut of the weighted graph gives a cut of the simple graph. -/
theorem Fits.exists_realizes (h : W.Fits) (side : C → ZMod 2) : ∃ S, W.Realizes S side :=
  (Graph.Cut.vertices_surjective (W.cliques side 0)).imp fun _ => h.realizes

/-- Conversely, every cut of the simple graph splits a clique or comes from the weighted graph. In the second case we may
name the sides so that a given node is on side 0. -/
theorem Fits.splits_or_realizes (h : W.Fits) (S : W.toGraph.Cut) (c₀ : C) :
    (∃ c, 2 ≤ W.weight c ∧ W.weight c ≤ S.edges + 1) ∨ ∃ side, side c₀ = 0 ∧ W.Realizes S side := by
  classical
  by_cases split : ∃ c i j, (⟨c, i⟩ : W.Vertex) ∈ S.vertices ∧ (⟨c, j⟩ : W.Vertex) ∉ S.vertices
  · obtain ⟨c, i, j, hi, hj⟩ := split
    exact .inl ⟨c, S.edges_eq ▸ weight_le_of_split hi hj⟩
  let inside (c : C) : ZMod 2 := if ∃ i, (⟨c, i⟩ : W.Vertex) ∈ S.vertices then 1 else 0
  refine .inr ⟨fun c => inside c - inside c₀, sub_self _, h.realizes (b := 1 - inside c₀) (Finset.ext fun x => ?_)⟩
  suffices x ∈ S.vertices ↔ ∃ i, (⟨x.1, i⟩ : W.Vertex) ∈ S.vertices by simpa [cliques, inside]
  exact ⟨fun mem => ⟨x.2, mem⟩, fun ⟨i, hi⟩ => by_contra fun out => split ⟨x.1, i, x.2, hi, out⟩⟩

/-- The simple graph is computed from the tables of weights and of multiplicities, written in unary. -/
theorem ptime_toGraph {I : Type} {e : I → Tree} {C : I → Type} [∀ a, Fintype (C a)] [∀ a, Coded (C a)]
    {W : ∀ a, WeightedGraph (C a)} (weight : PTime e fun a => (W a).weight) (edges : PTime e fun a => (W a).edges) :
    PTime e fun a => (W a).toGraph := by
  have nodes := weight.listed
  refine ptime_of (by ptime) ?_
  simp only [blowUp, SimpleGraph.fromRel_adj, Joins]
  ptime

end WeightedGraph

end MinimumBisection
