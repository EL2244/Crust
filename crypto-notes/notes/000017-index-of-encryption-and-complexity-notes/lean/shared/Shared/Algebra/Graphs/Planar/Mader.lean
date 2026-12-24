import Shared.Algebra.Graphs.Walks

/-! # Many edges force a complete minor

Mader's theorem: for `k ≤ 3`, a graph with `n ≥ k` vertices and more than `k n - k (k + 1) / 2` edges has a complete minor of
order `k + 2`. In particular, more than `3 n - 6` edges force a `K₅` minor.

In a smallest counterexample every edge lies in `k` triangles, or else it could be contracted. So the neighborhood of a
vertex of low degree is dense enough for the case `k - 1`, and the vertex itself extends the minor that is found there. -/

open Finset

namespace SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

/-- Some edge joins `S` to `T`. -/
def Touches (S T : Set V) : Prop := ∃ x ∈ S, ∃ y ∈ T, G.Adj x y

/-- The sets of vertices that can be contracted to one vertex: the finite connected sets (`contractible_iff`). -/
inductive Contractible : Set V → Prop
  | singleton (v : V) : Contractible {v}
  | union {S T : Set V} : Contractible S → Contractible T → G.Touches S T → Contractible (S ∪ T)

/-- `U` contains `n` disjoint connected sets, every two of which are joined by an edge. -/
def HasCliqueMinorIn (U : Finset V) (n : ℕ) : Prop :=
  ∃ B : Fin n → Set V, (∀ i, G.Contractible (B i)) ∧ (∀ i, ∀ x ∈ B i, x ∈ U) ∧
    ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ G.Touches (B i) (B j)

/-- The vertex `u` is given all the neighbors of `v`. With `v` left out, this is the contraction of the edge `uv`. -/
def absorb (u v : V) : SimpleGraph V := G ⊔ fromRel fun x y => x = u ∧ G.Adj v y

instance [DecidableEq V] [DecidableRel G.Adj] (u v : V) : DecidableRel (G.absorb u v).Adj :=
  inferInstanceAs (DecidableRel (G ⊔ fromRel fun x y => x = u ∧ G.Adj v y).Adj)

variable {G} {H : SimpleGraph V} {U W : Finset V} {u v : V} {n : ℕ}

theorem contractible_iff {S : Set V} : G.Contractible S ↔ S.Finite ∧ (G.induce S).Connected := by
  constructor
  · intro h
    induction h with
    | singleton v => exact ⟨Set.finite_singleton v, .of_subsingleton⟩
    | union _ _ t hS hT =>
      obtain ⟨x, hx, y, hy, a⟩ := t
      exact ⟨hS.1.union hT.1, connected_induce_union hS.2.preconnected hT.2.preconnected hx hy a⟩
  · rintro ⟨finite, connected⟩
    obtain ⟨v, hv⟩ := connected.nonempty
    obtain ⟨T, max⟩ := Set.Finite.exists_maximal (s := {T | T ⊆ S ∧ v ∈ T ∧ G.Contractible T})
      (finite.finite_subsets.subset fun _ h => h.1) ⟨{v}, by simpa, rfl, .singleton v⟩
    obtain ⟨sub, mem, hT⟩ := max.1
    suffices S ⊆ T from sub.antisymm this ▸ hT
    refine fun w hw => by_contra fun out => ?_
    obtain ⟨a, ha, b, hb, e⟩ := (connected ⟨v, hv⟩ ⟨w, hw⟩).exists_boundary_edge (S := {x | x.1 ∈ T}) mem out
    exact hb (max.2 (y := T ∪ {b.1}) ⟨Set.union_subset sub (by simp), .inl mem,
      hT.union (.singleton _) ⟨a, ha, b, rfl, e⟩⟩ Set.subset_union_left (.inr rfl))

/-! ## Three ways to get a minor -/

theorem Touches.mono {S T : Set V} (h : G.Touches S T) (hG : G ≤ H) : H.Touches S T :=
  let ⟨x, hx, y, hy, a⟩ := h; ⟨x, hx, y, hy, hG a⟩

theorem Contractible.mono {S : Set V} (h : G.Contractible S) (hG : G ≤ H) : H.Contractible S := by
  induction h with
  | singleton v => exact .singleton v
  | union _ _ t hS hT => exact hS.union hT (t.mono hG)

theorem Contractible.nonempty {S : Set V} (h : G.Contractible S) : ∃ x, x ∈ S := by
  cases h with
  | singleton x => exact ⟨x, rfl⟩
  | union _ _ t => exact t.imp fun _ h => .inl h.1

/-- A minor of a subgraph is a minor. -/
theorem HasCliqueMinorIn.mono (h : G.HasCliqueMinorIn W n) (hG : G ≤ H) (hU : W ⊆ U) : H.HasCliqueMinorIn U n :=
  let ⟨B, hc, hW, hB⟩ := h
  ⟨B, fun i => (hc i).mono hG, fun i x hx => hU (hW i x hx), fun i j ne => ⟨(hB i j ne).1, (hB i j ne).2.mono hG⟩⟩

/-- A minor of a contraction is a minor: put `v` back into the set that contains `u`. -/
theorem HasCliqueMinorIn.of_absorb [DecidableEq V] (h : (G.absorb u v).HasCliqueMinorIn (U.erase v) n) (hv : v ∈ U)
    (huv : G.Adj u v) : G.HasCliqueMinorIn U n := by
  let lift (S : Set V) : Set V := {x | x ∈ S ∨ x = v ∧ u ∈ S}
  have touches {S T} : (G.absorb u v).Touches S T → G.Touches (lift S) (lift T) := by
    rintro ⟨x, hx, y, hy, a | ⟨-, ⟨rfl, a⟩ | ⟨rfl, a⟩⟩⟩
    · exact ⟨x, .inl hx, y, .inl hy, a⟩
    · exact ⟨v, .inr ⟨rfl, hx⟩, y, .inl hy, a⟩
    · exact ⟨x, .inl hx, v, .inr ⟨rfl, hy⟩, a.symm⟩
  have contractible {S} (hS : (G.absorb u v).Contractible S) : G.Contractible (lift S) := by
    induction hS with
    | singleton x =>
      by_cases hx : u = x
      · rw [show lift {x} = {u} ∪ {v} by ext; simp [lift, hx, or_comm]]
        exact .union (.singleton u) (.singleton v) ⟨u, rfl, v, rfl, huv⟩
      · rw [show lift {x} = {x} by ext; simp [lift, hx]]
        exact .singleton x
    | @union S T _ _ t hS hT =>
      rw [show lift (S ∪ T) = lift S ∪ lift T by ext; simp only [lift, Set.mem_union, Set.mem_ofPred_eq]; tauto]
      exact hS.union hT (touches t)
  obtain ⟨B, hc, hU, hB⟩ := h
  refine ⟨fun i => lift (B i), fun i => contractible (hc i), ?_, fun i j ne => ⟨?_, touches (hB i j ne).2⟩⟩
  · rintro i x (hx | ⟨rfl, -⟩)
    exacts [mem_of_mem_erase (hU i x hx), hv]
  · have disjoint := Set.disjoint_left.1 (hB i j ne).1
    refine Set.disjoint_left.2 ?_
    rintro x (hi | hi) (hj | hj)
    exacts [disjoint hi hj, ne_of_mem_erase (hU i x hi) hj.1, ne_of_mem_erase (hU j x hj) hi.1, disjoint hi.2 hj.2]

variable [Fintype V]

section Counting
variable [DecidableEq V] [DecidableRel G.Adj]

/-- A vertex extends every complete minor among its neighbors. -/
theorem HasCliqueMinorIn.cone (h : G.HasCliqueMinorIn (G.neighborFinset v ∩ U) n) (hv : v ∈ U) :
    G.HasCliqueMinorIn U (n + 1) := by
  obtain ⟨B, hc, hU, hB⟩ := h
  simp only [mem_inter, mem_neighborFinset] at hU
  have disjoint (i) : Disjoint {v} (B i) := Set.disjoint_left.2 fun x hx h => (hU i x h).1.ne' hx
  refine ⟨Fin.cases {v} B, Fin.cases (.singleton v) hc,
    Fin.cases (by rintro x rfl; exact hv) fun i x hx => (hU i x hx).2, fun i j ne => ?_⟩
  cases i using Fin.cases <;> cases j using Fin.cases
  case zero.zero => exact absurd rfl ne
  case zero.succ j => exact let ⟨x, hx⟩ := (hc j).nonempty; ⟨disjoint j, v, rfl, x, hx, (hU j x hx).1⟩
  case succ.zero i => exact let ⟨x, hx⟩ := (hc i).nonempty; ⟨(disjoint i).symm, x, hx, v, rfl, (hU i x hx).1.symm⟩
  case succ.succ i j => exact hB i j fun e => ne (congrArg _ e)

/-! ## Counting the edges that are lost

`G.interedges U U` contains each edge inside `U` twice. -/

variable (G) in
/-- Deleting a vertex loses the edges at it. -/
theorem card_interedges_erase_add (hv : v ∈ U) :
    #(G.interedges (U.erase v) (U.erase v)) + 2 * #(G.neighborFinset v ∩ U) = #(G.interedges U U) := by
  classical
  have degree : #(G.neighborFinset v ∩ U) = ∑ w ∈ U.erase v, if G.Adj v w then 1 else 0 := by
    rw [← card_filter]; congr 1; ext w
    simp only [mem_inter, mem_neighborFinset, mem_filter, mem_erase]
    exact ⟨fun h => ⟨⟨h.1.ne', h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  simp only [card_interedges, ← add_sum_erase U _ hv, sum_add_distrib, degree, G.adj_comm _ v, G.irrefl, ite_false]
  omega

/-- Contracting an edge loses that edge, and one more for each triangle that contains it. -/
theorem card_interedges_le_absorb (hu : u ∈ U) (hv : v ∈ U) (huv : G.Adj u v) :
    #(G.interedges U U) ≤ #((G.absorb u v).interedges (U.erase v) (U.erase v)) +
      2 * (#(G.neighborFinset u ∩ (G.neighborFinset v ∩ U)) + 1) := by
  have hu' : u ∈ U.erase v := mem_erase.2 ⟨huv.ne, hu⟩
  rw [← G.card_interedges_erase_add hv, ← G.card_interedges_erase_add hu', ← card_interedges_erase_add _ hu']
  generalize (U.erase v).erase u = W
  have rest : #(G.interedges W W) ≤ #((G.absorb u v).interedges W W) :=
    card_le_card fun p => by simp only [mem_interedges_iff]; simp +contextual [absorb]
  have either : #(G.neighborFinset u ∩ U.erase v ∪ (G.neighborFinset v ∩ U).erase u) ≤
      #((G.absorb u v).neighborFinset u ∩ U.erase v) :=
    card_le_card fun x => by have := @Adj.ne' _ G v x; rw [mem_inter, mem_neighborFinset]; simp [absorb]; grind
  have both : #(G.neighborFinset u ∩ U.erase v ∩ (G.neighborFinset v ∩ U).erase u) ≤
      #(G.neighborFinset u ∩ (G.neighborFinset v ∩ U)) := card_le_card fun x => by simp +contextual
  have := card_union_add_card_inter (G.neighborFinset u ∩ U.erase v) ((G.neighborFinset v ∩ U).erase u)
  have := pred_card_le_card_erase (s := G.neighborFinset v ∩ U) (a := u)
  omega

/-- Deleting an edge loses only that edge. -/
theorem card_interedges_deleteEdge_add (hu : u ∈ U) (hv : v ∈ U) (huv : G.Adj u v) :
    #((G.deleteEdges {s(u, v)}).interedges U U) + 2 = #(G.interedges U U) := by
  have sub : {(u, v), (v, u)} ⊆ G.interedges U U := by simp [insert_subset_iff, mem_interedges_iff, hu, hv, huv, huv.symm]
  rw [← card_sdiff_add_card_eq_card sub, card_pair (by simp [huv.ne])]
  congr 2; ext ⟨x, y⟩; simp [mem_interedges_iff, and_assoc]

variable (G) in
/-- If every vertex of `U` has `d` neighbors in `U`, then `U` contains `d |U| / 2` edges. -/
theorem mul_card_le_card_interedges {d : ℕ} (h : ∀ v ∈ U, d ≤ #(G.neighborFinset v ∩ U)) :
    d * #U ≤ #(G.interedges U U) := by
  classical
  rw [card_interedges, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun v hv => (h v hv).trans_eq ?_
  rw [← card_filter]; congr 1; ext; simp [and_comm]

end Counting

/-! ## Mader's theorem -/

/-- **Mader's theorem**, for the complete minors of order at most five. -/
theorem hasCliqueMinorIn_of_many_edges {k : ℕ} (hk : k ≤ 3) (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (hU : k ≤ #U) (many : 2 * k * #U < #(G.interedges U U) + k * (k + 1)) : G.HasCliqueMinorIn U (k + 2) := by
  classical
  induction hn : #U using Nat.strong_induction_on generalizing k G U with | _ n fewerVertices =>
  induction hm : #(G.interedges U U) using Nat.strong_induction_on generalizing G with | _ m fewerEdges =>
  subst hn hm
  -- There are more than `k` vertices, since even the complete graph on `k` vertices has too few edges.
  have large : k < #U := by
    have : #(G.interedges U U) ≤ #U.offDiag := card_le_card fun p => by simp +contextual [mem_interedges_iff, G.ne_of_adj]
    rw [offDiag_card] at this
    refine hU.lt_of_ne fun e => ?_
    rw [← e] at this many
    interval_cases k <;> omega
  have erased {v} (hv : v ∈ U) : #(U.erase v) + 1 = #U := card_erase_add_one hv
  by_cases low : ∀ v ∈ U, 6 ≤ #(G.neighborFinset v ∩ U)
  · -- If all degrees are at least 6, there is an edge to spare.
    obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < #U)
    obtain ⟨v, hv⟩ := card_pos.1 (lt_of_lt_of_le (by omega) (low u hu))
    rw [mem_inter, mem_neighborFinset] at hv
    have := card_interedges_deleteEdge_add hu hv.2 hv.1
    have := G.mul_card_le_card_interedges low
    exact (fewerEdges _ (by omega) (G.deleteEdges {s(u, v)}) (by interval_cases k <;> omega) rfl).mono
      (deleteEdges_le _) subset_rfl
  push Not at low
  obtain ⟨v, hv, low⟩ := low
  have := erased hv
  by_cases degree : #(G.neighborFinset v ∩ U) ≤ k
  · -- A vertex of degree at most `k` can be deleted.
    have := G.card_interedges_erase_add hv
    exact (fewerVertices _ (by omega) hk G (U.erase v) (by omega) (by interval_cases k <;> omega) rfl).mono le_rfl
      (erase_subset _ _)
  by_cases triangles : ∀ u ∈ G.neighborFinset v ∩ U, k ≤ #(G.neighborFinset u ∩ (G.neighborFinset v ∩ U))
  · -- If every edge at `v` lies in `k` triangles, the neighbors of `v` contain a complete minor of order `k + 1`.
    refine HasCliqueMinorIn.cone ?_ hv
    obtain _ | k := k
    · obtain ⟨u, hu⟩ := card_pos.1 (not_le.1 degree)
      exact HasCliqueMinorIn.cone ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩ hu
    have := G.mul_card_le_card_interedges triangles
    have smaller : #(G.neighborFinset v ∩ U) ≤ #(U.erase v) :=
      card_le_card fun x hx => by rw [mem_inter, mem_neighborFinset] at hx; exact mem_erase.2 ⟨hx.1.ne', hx.2⟩
    have hk' : k ≤ 2 := by omega
    exact fewerVertices _ (by omega) (by omega) G _ (by omega) (by interval_cases k <;> omega) rfl
  · -- An edge in fewer than `k` triangles can be contracted.
    push Not at triangles
    obtain ⟨u, hu, few⟩ := triangles
    rw [mem_inter, mem_neighborFinset] at hu
    have := card_interedges_le_absorb hu.2 hv hu.1.symm
    exact (fewerVertices _ (by omega) hk (G.absorb u v) (U.erase v) (by omega) (by interval_cases k <;> omega)
      rfl).of_absorb hv hu.1.symm

end SimpleGraph
