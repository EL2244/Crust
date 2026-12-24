import Mathlib

/-! # Forests

The elements of `E` are the edges of a bipartite multigraph, and the edge `i` joins `r i` on the left to `d i` on the right.
This file has the counting step of Lemma 11.3: a forest with few leaves has few edges at any small set of vertices. -/

namespace QuantumLubyRackoff.Five
open Finset
variable {E V : Type} [DecidableEq V] {r d f : E → V} {I J Q R : Finset E} {S : Finset V}

/-- The edges in `I` form a forest: every nonempty set of them has more endpoints than edges. Two parallel edges count as a
cycle, which a `SimpleGraph` would not see. -/
def Acyclic (r d : E → V) (I : Finset E) : Prop := ∀ R ⊆ I, R.Nonempty → #R < #(R.image r) + #(R.image d)

theorem acyclic_empty : Acyclic r d ∅ := fun _ sub nonempty => absurd (subset_empty.1 sub) nonempty.ne_empty

theorem Acyclic.mono (h : Acyclic r d I) (sub : J ⊆ I) : Acyclic r d J := fun R hR => h R (hR.trans sub)

theorem Acyclic.symm (h : Acyclic r d I) : Acyclic d r I := fun R sub nonempty => (h R sub nonempty).trans_eq (add_comm _ _)

/-- An edge that leads to a new vertex closes no cycle. -/
theorem Acyclic.insert_leaf [DecidableEq E] (h : Acyclic r d J) {e : E} (leaf : d e ∉ J.image d) :
    Acyclic r d (insert e J) := by
  intro R sub nonempty
  have rest : R.erase e ⊆ J := subset_insert_iff.1 sub
  by_cases he : e ∈ R
  · have : #((R.erase e).image d) < #(R.image d) := card_lt_card
      ⟨image_subset_image (erase_subset e R), fun sub => leaf (image_subset_image rest (sub (mem_image_of_mem d he)))⟩
    have : #((R.erase e).image r) ≤ #(R.image r) := card_le_card (image_subset_image (erase_subset e R))
    have := card_erase_add_one he
    have := card_pos.2 (nonempty.image r)
    have := h _ rest ∘ card_pos.1
    omega
  · exact h R (erase_eq_of_notMem he ▸ rest) nonempty

/-- On the side `f`, every leaf of the graph `R` lies in `S`. -/
def LeavesIn (f : E → V) (S : Finset V) (R : Finset E) : Prop := ∀ i ∈ R, f i ∉ S → ∃ j ∈ R, j ≠ i ∧ f j = f i

/-- The vertices outside `S` take up at least two edges each. -/
theorem LeavesIn.card_le (h : LeavesIn f S R) : #{i ∈ R | f i ∈ S} + 2 * #(R.image f) ≤ #R + 2 * #S := by
  have outside : 2 * #({i ∈ R | f i ∉ S}.image f) ≤ #{i ∈ R | f i ∉ S} := mul_card_image_le_card _ 2 fun v hv => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
    rw [mem_filter] at hi
    obtain ⟨j, hj, ne, same⟩ := h i hi.1 hi.2
    exact one_lt_card.2 ⟨j, by simp [hj, same, hi], i, by simp [hi], ne⟩
  have vertices : #(R.image f) ≤ #({i ∈ R | f i ∉ S}.image f) + #S := by
    refine (card_le_card (image_subset_iff.2 fun i hi => ?_)).trans (card_union_le _ _)
    exact mem_union.2 (or_iff_not_imp_right.2 fun out => mem_image_of_mem f (mem_filter.2 ⟨hi, out⟩))
  have := card_filter_add_card_filter_not (s := R) (f · ∈ S)
  omega

/-- Consider the subgraphs of a forest whose leaves are all endpoints of the edges `Q`, or the vertex `r₀`. Together they
have at most `3 #Q` edges at the left ones among these vertices. -/
theorem Acyclic.exists_few_edges (forest : Acyclic r d J) (sub : Q ⊆ J) (nonempty : Q.Nonempty) (r₀ : V) :
    ∃ C : Finset E, Q ⊆ C ∧ #C ≤ 3 * #Q ∧ ∀ R ⊆ J, LeavesIn r (insert r₀ (Q.image r)) R → LeavesIn d (Q.image d) R →
      ∀ i ∈ R, r i ∈ insert r₀ (Q.image r) → i ∈ C := by
  classical
  -- The union `T` of these subgraphs is again one of them.
  obtain ⟨T, mem⟩ : ∃ T : Finset E,
      ∀ i, i ∈ T ↔ i ∈ J ∧ ∃ R ⊆ J, LeavesIn r (insert r₀ (Q.image r)) R ∧ LeavesIn d (Q.image d) R ∧ i ∈ R :=
    ⟨J.filter _, fun _ => mem_filter⟩
  have left : LeavesIn r (insert r₀ (Q.image r)) T := fun i hi out => by
    obtain ⟨-, R, hR, hr, hd, hi⟩ := (mem i).1 hi
    exact (hr i hi out).imp fun j hj => ⟨(mem j).2 ⟨hR hj.1, R, hR, hr, hd, hj.1⟩, hj.2⟩
  have right : LeavesIn d (Q.image d) T := fun i hi out => by
    obtain ⟨-, R, hR, hr, hd, hi⟩ := (mem i).1 hi
    exact (hd i hi out).imp fun j hj => ⟨(mem j).2 ⟨hR hj.1, R, hR, hr, hd, hj.1⟩, hj.2⟩
  have contains : Q ⊆ T := fun i hi => (mem i).2 ⟨sub hi, Q, sub,
    fun j hj out => absurd (mem_insert_of_mem (mem_image_of_mem r hj)) out,
    fun j hj out => absurd (mem_image_of_mem d hj) out, hi⟩
  refine ⟨{i ∈ T | r i ∈ insert r₀ (Q.image r)},
    fun i hi => mem_filter.2 ⟨contains hi, mem_insert_of_mem (mem_image_of_mem r hi)⟩, ?_,
    fun R hR hr hd i hi inside => mem_filter.2 ⟨(mem i).2 ⟨hR hi, R, hR, hr, hd, hi⟩, inside⟩⟩
  -- Count the edges of `T` from both sides, and compare with the number of its vertices.
  have := forest T (fun i hi => ((mem i).1 hi).1) (nonempty.mono contains)
  have := left.card_le
  have := right.card_le
  have : #Q ≤ #{i ∈ T | d i ∈ Q.image d} := card_le_card fun i hi => mem_filter.2 ⟨contains hi, mem_image_of_mem d hi⟩
  have : #(insert r₀ (Q.image r)) ≤ #Q + 1 := (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)
  have : #(Q.image d) ≤ #Q := card_image_le
  omega

end QuantumLubyRackoff.Five
