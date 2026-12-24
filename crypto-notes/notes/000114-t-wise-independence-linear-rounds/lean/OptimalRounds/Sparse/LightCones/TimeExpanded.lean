import OptimalRounds.Sparse.LightCones.Basic
import OptimalRounds.Sparse.LightCones.Labels

/-!
# Counting edges in the time-expanded graph

The time-expanded graph has a copy of every column and of every position for each round. Of a subgraph we record only
how many copies of each column and of each position it contains. This file has the two bounds on its number of edges
that prove Lemma 13.4. Light cones that meet give a subgraph with many edges, and (Multiscale-sparsity) allows only few.
-/

noncomputable section

open Finset

namespace OptimalRounds.Sparse.ColumnGraph

variable {Pos : Type} [Fintype Pos] {m a : ℕ} {H : ColumnGraph Pos m a}

/-! ## The upper bound -/

theorem sum_eq_sum_pred_add {α : Type} [Fintype α] (f : α → ℕ) : ∑ x, f x = ∑ x, (f x - 1) + #{x | 0 < f x} := by
  rw [card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by split <;> omega

/-- (Multiscale-sparsity) for a subgraph that extends over `n` rounds. Apply the condition to the columns that occur at
least once, then to those that occur at least twice, and so on. -/
theorem MultiscaleSparsity.sum_le {Δ₀ h : ℕ} (sparse : H.MultiscaleSparsity Δ₀) (hh : 1 ≤ h) (n : ℕ)
    (vertices : Fin m → ℕ) (edges : Pos → ℕ) (rounds : ∀ c, vertices c ≤ n)
    (ends : ∀ i, edges i ≤ vertices (H.input i) ∧ edges i ≤ vertices (H.output i))
    (small : Δ₀ ^ h * ∑ c, vertices c ≤ m) :
    16 * h * ∑ i, edges i ≤ (16 * h + 1) * ∑ c, vertices c + 16 * h * n := by
  induction n generalizing vertices edges with
  | zero => simp [show ∀ i, edges i = 0 from fun i => Nat.le_zero.1 ((ends i).1.trans (rounds _))]
  | succ n ih =>
    rw [sum_eq_sum_pred_add vertices, mul_add] at small
    have rest := ih (vertices · - 1) (edges · - 1) (fun c => by have := rounds c; omega)
      (fun i => by have := ends i; omega) (by omega)
    have first : 16 * h * #{i | 0 < edges i} ≤ (16 * h + 1) * #{c | 0 < vertices c} + 16 * h := by
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun i => ?_)) (sparse h hh _ (by omega))
      have := ends i
      simp only [mem_filter, mem_univ, true_and]
      omega
    rw [sum_eq_sum_pred_add vertices, sum_eq_sum_pred_add edges]
    linarith

/-! ## The lower bound -/

variable [DecidableEq Pos]

/-- A subgraph of the time-expanded graph that lies in the `h` rounds before the positions `A`, and contains the
vertices at which these positions are attached. -/
structure Past (H : ColumnGraph Pos m a) (h : ℕ) (A : Finset Pos) where
  /-- The number of copies of a column. -/
  vertices : Fin m → ℕ
  /-- The number of copies of a position, not counting `A` itself. -/
  edges : Pos → ℕ
  vertices_le : ∀ c, vertices c ≤ h
  le_input : ∀ i, edges i ≤ vertices (H.input i)
  le_output : ∀ i, edges i + (if i ∈ A then 1 else 0) ≤ vertices (H.output i)

section Walks

variable {ι : Type} [Fintype ι] (p : ι → ℕ → Pos)

/-- The edges that a family of walks uses at time `j`. -/
def edgesAt (j : ℕ) : Finset Pos := univ.image (p · j)

/-- The union of a family of walks. -/
def Past.ofWalks {g : ℕ} (walk : ∀ k, H.IsWalk g (p k)) : H.Past (g + 1) (edgesAt p 0) where
  vertices c := ∑ j ∈ range (g + 1), if c ∈ (edgesAt p j).image H.output then 1 else 0
  edges i := ∑ j ∈ range g, if i ∈ edgesAt p (j + 1) then 1 else 0
  vertices_le c := by rw [← card_filter]; exact (card_filter_le _ _).trans (card_range _).le
  le_input i := by
    rw [← card_filter, ← card_filter]
    refine card_le_card fun j hj => ?_
    obtain ⟨early, used⟩ := mem_filter.1 hj
    obtain ⟨k, -, rfl⟩ := mem_image.1 used
    rw [walk k j (mem_range.1 early)]
    exact mem_filter.2 ⟨by grind, mem_image_of_mem _ (mem_image_of_mem _ (mem_univ k))⟩
  le_output i := by
    rw [← sum_range_succ' fun j => if i ∈ edgesAt p j then 1 else 0, ← card_filter, ← card_filter]
    exact card_le_card fun j hj => mem_filter.2 ((mem_filter.1 hj).imp id (mem_image_of_mem _))

/-- In the union of a family of walks, the vertices number at most the edges plus the components. The components are
given by labels on the starts of the walks, and walks that end at the same vertex have the same label. -/
theorem exists_label_of_walks (g : ℕ) (walk : ∀ k, H.IsWalk g (p k)) : ∃ label : Pos → Pos,
    (∀ k k', H.output (p k g) = H.output (p k' g) → label (p k 0) = label (p k' 0)) ∧
    ∑ j ∈ range (g + 1), #((edgesAt p j).image H.output) ≤
      ∑ j ∈ range g, #(edgesAt p (j + 1)) + #((edgesAt p 0).image label) := by
  induction g with
  | zero =>
    obtain ⟨merge, glued, count⟩ := exists_merge (p · 0) H.output (p · 0) (fun _ _ => id) univ
    refine ⟨merge, fun k k' => glued k (mem_univ _) k' (mem_univ _), ?_⟩
    have := count (edgesAt p 0)
    simp only [edgesAt, zero_add, sum_range_one, sum_range_zero] at this ⊢
    omega
  | succ g ih =>
    obtain ⟨label, glued, count⟩ := ih fun k j hj => walk k j (by omega)
    obtain ⟨merge, glued', count'⟩ := exists_merge (p · (g + 1)) H.output (fun k => label (p k 0))
      (fun k k' same => glued k k' (by rw [← walk k g (by omega), ← walk k' g (by omega)]; exact congrArg _ same)) univ
    refine ⟨merge ∘ label, fun k k' => glued' k (mem_univ _) k' (mem_univ _), ?_⟩
    have : _ + #((edgesAt p (g + 1)).image H.output) ≤ _ + #(edgesAt p (g + 1)) := count' ((edgesAt p 0).image label)
    rw [sum_range_succ, sum_range_succ fun j => #(edgesAt p (j + 1)), ← image_image]
    omega

end Walks

theorem sum_sum_ite_mem {α : Type} [Fintype α] [DecidableEq α] (s : Finset ℕ) (X : ℕ → Finset α) :
    ∑ x, ∑ j ∈ s, (if x ∈ X j then 1 else 0) = ∑ j ∈ s, #(X j) := by
  rw [sum_comm]
  simp

/-- **The lower bound.** Join two positions of `A` if their light cones meet. For each edge of a spanning forest take
two walks to a common position. Their union has at most `2 h |A|` vertices, and no more components than `A` has
parts. -/
theorem exists_past (H : ColumnGraph Pos m a) {h : ℕ} (hh : 1 ≤ h) (A : Finset Pos) :
    ∃ (label : Pos → Pos) (past : H.Past h A),
      (∀ i ∈ A, ∀ i' ∈ A, ¬Disjoint (H.lightCone h {i}) (H.lightCone h {i'}) → label i = label i') ∧
      ∑ c, past.vertices c ≤ 2 * h * #A ∧ ∑ c, past.vertices c ≤ ∑ i, past.edges i + #(A.image label) := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hh
  obtain ⟨parent, meets, spanning⟩ := exists_parent Pos
    (r := fun i i' : A => ¬Disjoint (H.lightCone (g + 1) {i.1}) (H.lightCone (g + 1) {i'.1}))
    (fun i disjoint => by simpa using disjoint_lightCone_of_le (Nat.zero_le _) disjoint)
    (fun _ _ meet disjoint => meet disjoint.symm)
  have two_walks (i : A) : ∃ q : Bool → ℕ → Pos, (∀ s, H.IsWalk g (q s)) ∧ q false 0 = i ∧ q true 0 = parent i ∧
      H.output (q false g) = H.output (q true g) := by
    obtain ⟨j, hj, hj'⟩ := not_disjoint_iff.1 (meets i)
    obtain ⟨q, walk, start, finish⟩ := mem_lightCone.1 hj
    obtain ⟨q', walk', start', finish'⟩ := mem_lightCone.1 hj'
    refine ⟨fun s => bif s then q' else q, ?_, mem_singleton.1 start, mem_singleton.1 start', ?_⟩
    · exact Bool.forall_bool.2 ⟨fun l hl => walk l (by omega), fun l hl => walk' l (by omega)⟩
    · exact (walk g (by omega)).symm.trans (finish ▸ finish' ▸ walk' g (by omega))
  choose q walk start start' meet using two_walks
  let p (k : A × Bool) : ℕ → Pos := q k.1 k.2
  have starts : edgesAt p 0 = A := by
    refine Subset.antisymm (image_subset_iff.2 ?_) fun i hi => mem_image.2 ⟨(⟨i, hi⟩, false), mem_univ _, start _⟩
    rintro ⟨i, _ | _⟩ - <;> simp [p, start, start']
  obtain ⟨label, glued, count⟩ := exists_label_of_walks p g fun k => walk k.1 k.2
  let past := Past.ofWalks p fun k => walk k.1 k.2
  refine ⟨label, { past with le_output := by simpa only [starts] using past.le_output }, ?_, ?_, ?_⟩
  · refine fun i hi i' hi' => spanning (fun i => label i) (fun i => ?_) ⟨i, hi⟩ ⟨i', hi'⟩
    simpa only [p, start, start'] using glued (i, false) (i, true) (meet i)
  · calc ∑ c, past.vertices c = ∑ j ∈ range (g + 1), #((edgesAt p j).image H.output) :=
          sum_sum_ite_mem (range (g + 1)) fun j => (edgesAt p j).image H.output
      _ ≤ ∑ j ∈ range (g + 1), #(univ : Finset (A × Bool)) := sum_le_sum fun j _ => card_image_le.trans card_image_le
      _ = 2 * (g + 1) * #A := by simp; ring
  · simpa only [past, Past.ofWalks, sum_sum_ite_mem, starts] using count

end OptimalRounds.Sparse.ColumnGraph
