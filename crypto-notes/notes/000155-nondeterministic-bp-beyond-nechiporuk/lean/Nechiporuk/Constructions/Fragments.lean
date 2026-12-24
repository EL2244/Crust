import Nechiporuk.Basic.Networks

/-!
# Unfinished networks

We build a network backwards from the sink, one node at a time. While it is unfinished it is acyclic, and some of its edges
end in *exits*, which are the elements of a type `β`. In the end each exit is identified with the sink, or with a node.
Only the second can create a cycle.
-/

noncomputable section

namespace Nechiporuk

open Finset Classical

variable {ι β : Type}

/-- What a node computes: for each input and each exit, the number of consistent paths from the node to the exit. -/
abbrev Counts (ι β : Type) := (ι → Bool) → β → ℕ

/-- What an exit computes. -/
def exit (b : β) : Counts ι β := fun _ b' => if b' = b then 1 else 0

/-- An acyclic network with exits, together with a topological order and with what each node computes. -/
structure Fragment (ι β : Type) where
  (Node Edge : Type)
  [finiteNodes : Fintype Node]
  [finiteEdges : Fintype Edge]
  tail : Edge → Node
  head : Edge → β ⊕ Node
  label : Edge → Label ι
  depth : Node → ℕ
  depth_lt : ∀ e v, head e = .inr v → depth v < depth (tail e)
  counts : Node → Counts ι β
  counts_eq : ∀ u x, counts u x = ∑ e, if tail e = u ∧ Consistent x (label e) then (head e).elim exit counts x else 0

attribute [instance] Fragment.finiteNodes Fragment.finiteEdges

namespace Fragment

variable (F : Fragment ι β)

/-- The number of labelled edges. -/
def size : ℕ := ∑ e, if (F.label e).isSome then 1 else 0

/-- The beginning of every construction: one node for each exit, joined to it by an unlabelled edge. -/
def initial (ι β : Type) [Fintype β] : Fragment ι β where
  Node := β
  Edge := β
  tail b := b
  head := .inl
  label _ := none
  depth := 0
  depth_lt := nofun
  counts := exit
  counts_eq := by simp

theorem size_initial [Fintype β] : (initial ι β).size = 0 := sum_eq_zero fun _ _ => rfl

/-- Add a node, with an edge labelled `label i` to each node `head i`. -/
def addNode {I : Type} [Fintype I] (label : I → Label ι) (head : I → F.Node) : Fragment ι β where
  Node := Option F.Node
  Edge := F.Edge ⊕ I
  tail := Sum.elim (some ∘ F.tail) fun _ => none
  head e := (e.elim F.head (.inr ∘ head)).map id some
  label := Sum.elim F.label label
  depth u := u.elim (univ.sup F.depth + 1) F.depth
  depth_lt e v h := by
    obtain ⟨w, hw, rfl⟩ : ∃ w, e.elim F.head (.inr ∘ head) = .inr w ∧ some w = v := by
      revert h; cases e.elim F.head (.inr ∘ head) <;> simp
    cases e
    exacts [F.depth_lt _ w hw, Nat.lt_succ_of_le (le_sup (f := F.depth) (mem_univ w))]
  counts u := u.elim (fun x => ∑ i, if Consistent x (label i) then F.counts (head i) x else 0) F.counts
  counts_eq u x := by
    cases u
    · simp [Fintype.sum_sum_type]
    · simpa [Fintype.sum_sum_type, Sum.elim_map, Function.comp_def] using F.counts_eq _ x

/-! ## Closing the exits -/

/-- The network in which each exit `b` is identified with the node `target b`, or with the sink if that is `none`. -/
abbrev network (source : F.Node) (target : β → Option F.Node) : Network ι where
  Node := Option F.Node
  Edge := F.Edge
  tail e := some (F.tail e)
  head e := (F.head e).elim target some
  source := some source
  sink := none
  label := F.label

variable {F} {source : F.Node} {target : β → Option F.Node} {x : ι → Bool}

theorem size_network : (F.network source target).size = F.size := Network.size_eq_sum _

/-- If every exit leads to the sink, the result is a branching program. -/
theorem acyclic_network : (F.network source fun _ => none).Acyclic := by
  refine Graph.acyclic_of_rank (fun u : Option F.Node => OrderDual.toDual (u.elim 0 (F.depth · + 1))) fun e => ?_
  change ((F.head e).elim (fun _ => none) some).elim 0 (F.depth · + 1) < F.depth (F.tail e) + 1
  cases h : F.head e
  exacts [Nat.succ_pos _, Nat.succ_lt_succ (F.depth_lt e _ h)]

variable [Fintype β]

/-- There is no cycle at `x` if the exits can be ranked so that the consistent paths lead from each only to lower ones. -/
theorem acyclic_subgraph_network (rank : β → ℕ)
    (lower : ∀ b u b', target b = some u → F.counts u x b' ≠ 0 → rank b' < rank b) :
    ((F.network source target).subgraph x).Acyclic := by
  -- Order the nodes by the highest exit that they reach, and then by depth.
  let height (f : Counts ι β) : ℕ := sup {b | f x b ≠ 0} (rank · + 1)
  refine Graph.acyclic_of_rank (fun u : Option F.Node =>
    OrderDual.toDual (toLex (u.elim (0, 0) fun u => (height (F.counts u), F.depth u)))) fun ⟨e, consistent⟩ => ?_
  have le : height ((F.head e).elim exit F.counts) ≤ height (F.counts (F.tail e)) := by
    refine sup_mono fun b hb => mem_filter.2 ⟨mem_univ b, fun zero => (mem_filter.1 hb).2 ?_⟩
    rw [F.counts_eq, Finset.sum_apply, sum_eq_zero_iff] at zero
    simpa [show Consistent x (F.label e) from consistent] using zero e (mem_univ e)
  change toLex (((F.head e).elim target some).elim (0, 0) fun u => (height (F.counts u), F.depth u)) <
    toLex (height (F.counts (F.tail e)), F.depth (F.tail e))
  cases h : F.head e with
  | inr v => exact Prod.Lex.toLex_lt_toLex.2 ((h ▸ le).lt_or_eq.imp_right (⟨·, F.depth_lt e v h⟩))
  | inl b =>
    have lt : rank b < height (F.counts (F.tail e)) :=
      Nat.lt_of_succ_le ((le_sup (f := (rank · + 1)) (b := b) (by simp [h, exit])).trans le)
    rw [Sum.elim_inl]
    cases hb : target b
    · exact Prod.Lex.left _ _ (Nat.zero_lt_of_lt lt)
    · exact Prod.Lex.left _ _ (lt_of_le_of_lt (Finset.sup_le fun b' hb' => lower b _ b' hb (mem_filter.1 hb').2) lt)

/-- To count the accepting paths, it is enough to find the number `z b` of those that start at each exit. -/
theorem pathCount_network (acyclic : ((F.network source target).subgraph x).Acyclic) (z : β → ℕ)
    (solves : ∀ b, z b = (target b).elim 1 fun u => ∑ b', F.counts u x b' * z b') :
    (F.network source target).pathCount x = ∑ b, F.counts source x b * z b := by
  let paths (u : Option F.Node) : ℕ := u.elim 1 fun u => ∑ b, F.counts u x b * z b
  have paths_eq (w : β ⊕ F.Node) : paths (w.elim target some) = ∑ b, w.elim exit F.counts x b * z b := by
    cases w
    · simpa [exit] using (solves _).symm
    · rfl
  refine (Network.pathCount_eq_walkSum (R := ℕ) acyclic).trans
    (Network.walkSum_subgraph_unique acyclic (fun _ => 1) paths ?_ _)
  rintro (_ | u)
  · simp [paths]
  · change ∑ b, F.counts u x b * z b = _
    rw [F.counts_eq, ite_eq_right (Option.some_ne_none u), zero_add]
    simp only [paths_eq, Finset.sum_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    by_cases F.tail e = u <;> by_cases Consistent x (F.label e) <;> simp [*, -solves]

end Fragment

end Nechiporuk
