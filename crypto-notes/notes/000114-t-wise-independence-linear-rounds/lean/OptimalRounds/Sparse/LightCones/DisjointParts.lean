import OptimalRounds.Sparse.LightCones.TimeExpanded

/-!
# Parts with disjoint light cones

A set of positions of intermediate size falls into many small parts that do not interact for `h` rounds, either
backwards or forwards in time (Lemma 13.4). One direction can fail, as it does when the set grew from a single word. If
both failed, the two sides together would form a small subgraph with many cycles, which (Multiscale-sparsity) forbids.
-/

noncomputable section

open Finset

namespace OptimalRounds.Sparse.ColumnGraph

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] {m a h : ℕ} {H : ColumnGraph Pos m a} {A : Finset Pos}

/-- Of `|A| / 4` parts, at most `|A| / 9` have more than eight positions, so at least `|A| / 8` are small. -/
theorem splits_of_label (label : Pos → Pos) (many : #A ≤ 4 * #(A.image label))
    (meet : ∀ i ∈ A, ∀ i' ∈ A, ¬Disjoint (H.lightCone h {i}) (H.lightCone h {i'}) → label i = label i') :
    H.Splits h A := by
  let part (l : Pos) : Finset Pos := {i ∈ A | label i = l}
  let small : Finset Pos := {l ∈ A.image label | #(part l) ≤ 8}
  have nonempty {l} (hl : l ∈ small) : (part l).Nonempty :=
    let ⟨i, hi⟩ := mem_image.1 (mem_filter.1 hl).1
    ⟨i, mem_filter.2 hi⟩
  have few_large : 9 * #(A.image label) ≤ #A + 9 * #small := by
    rw [card_eq_sum_card_image label A, card_filter, card_eq_sum_ones, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun l _ => by change _ ≤ #(part l) + _; split <;> omega
  have distinct : #(small.image part) = #small := card_image_of_injOn fun l hl l' _ same => by
    obtain ⟨i, hi⟩ := nonempty hl
    exact (mem_filter.1 hi).2.symm.trans (mem_filter.1 (same ▸ hi : i ∈ part l')).2
  refine ⟨small.image part, by omega, forall_mem_image.2 fun l hl => ?_,
    forall_mem_image.2 fun l _ => forall_mem_image.2 fun l' _ ne => ?_⟩
  · refine ⟨filter_subset _ _, nonempty hl, (mem_filter.1 hl).2, disjoint_left.2 fun j inside outside => ?_⟩
    obtain ⟨i, hi, cone⟩ := mem_lightCone_iff_singleton.1 inside
    obtain ⟨i', hi', cone'⟩ := mem_lightCone_iff_singleton.1 outside
    obtain ⟨inA, rfl⟩ := mem_filter.1 hi
    obtain ⟨inA', other⟩ := mem_sdiff.1 hi'
    exact other (mem_filter.2 ⟨inA', meet i' inA' i inA (not_disjoint_iff.2 ⟨j, cone', cone⟩)⟩)
  · exact disjoint_left.2 fun i hi hi' => ne (congrArg part ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hi').2))

/-- **Lemma 13.4.** A set of between `8 h` and `m / (4 h Δ₀ ^ h)` positions has at least `|A| / 8` small parts, for the
backward or for the forward light cones of depth `h`. -/
theorem MultiscaleSparsity.splits {Δ₀ : ℕ} (sparse : H.MultiscaleSparsity Δ₀) (hh : 1 ≤ h) (large : 8 * h ≤ #A)
    (small : Δ₀ ^ h * (4 * h * #A) ≤ m) : H.Splits h A ∨ H.reverse.Splits h A := by
  obtain ⟨label, past, meet, size, lower⟩ := H.exists_past hh A
  obtain ⟨label', future, meet', size', lower'⟩ := H.reverse.exists_past hh A
  have size_both : ∑ c, past.vertices c + ∑ c, future.vertices c ≤ 4 * h * #A := by linarith
  -- Join the past and the future by the edges `A`.
  have upper := sparse.sum_le hh (h + h) (fun c => past.vertices c + future.vertices c)
    (fun i => past.edges i + future.edges i + if i ∈ A then 1 else 0)
    (fun c => add_le_add (past.vertices_le c) (future.vertices_le c))
    (fun i => ⟨by simpa only [add_assoc, reverse_output] using add_le_add (past.le_input i) (future.le_output i),
      by simpa only [add_right_comm, reverse_input] using add_le_add (past.le_output i) (future.le_input i)⟩)
    (by rw [sum_add_distrib]; exact (Nat.mul_le_mul_left _ size_both).trans small)
  have joining : ∑ i, (if i ∈ A then 1 else 0) = #A := by simp
  simp only [sum_add_distrib, joining] at upper
  -- So there are at most `|A| / 2` more edges than vertices, and the two sides have `|A| / 2` parts between them.
  have excess : 2 * (∑ i, past.edges i + ∑ i, future.edges i + #A) ≤
      2 * (∑ c, past.vertices c + ∑ c, future.vertices c) + #A :=
    Nat.le_of_mul_le_mul_left (c := 8 * h) (by linarith [Nat.mul_le_mul_left h large]) (by omega)
  obtain many | many : #A ≤ 4 * #(A.image label) ∨ #A ≤ 4 * #(A.image label') := by omega
  · exact .inl (splits_of_label label many meet)
  · exact .inr (splits_of_label label' many meet')

end OptimalRounds.Sparse.ColumnGraph
