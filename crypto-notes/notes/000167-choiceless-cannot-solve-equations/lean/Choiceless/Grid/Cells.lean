import Choiceless.Construction
/-! How the vertices, edges and faces of the grid fit together, and how many cells contain a given one. -/
namespace Choiceless
open Finset

variable {m : ℕ} {v : Vertex m} {i j : Fin 3} {e : Edge m} {f : Face m}

/-! ## Steps -/

theorem shift_of_ne (v : Vertex m) (h : j ≠ i) : shift v i j = v j := Function.update_of_ne h _ _

theorem val_shift (h : (v i : ℕ) < m) (k : Fin 3) : (shift v i k : ℕ) = v k + if k = i then 1 else 0 := by
  by_cases same : k = i
  · rw [same, ite_eq_left rfl, shift, Function.update_self]; exact Fin.val_add_one_of_lt h
  · rw [shift_of_ne v same, ite_eq_right same, add_zero]

theorem shift_comm (v : Vertex m) (i j : Fin 3) : shift (shift v i) j = shift (shift v j) i := by
  funext k
  simp only [shift, Function.update_apply]
  grind

theorem shift_ne_self (h : (v i : ℕ) < m) : shift v i ≠ v := fun same => by simpa [same] using val_shift h i

/-- In each direction, a vertex is the first or the second end of an edge. -/
theorem exists_tail [NeZero m] (v : Vertex m) (i : Fin 3) :
    ∃ u : Vertex m, (u i : ℕ) < m ∧ (v = u ∨ v = shift u i) := by
  by_cases h : (v i : ℕ) < m
  · exact ⟨v, h, .inl rfl⟩
  have := NeZero.pos m
  have inside : (Function.update v i ⟨m - 1, by omega⟩ i : ℕ) < m := by simpa using this
  refine ⟨_, inside, .inr (funext fun k => Fin.ext ?_)⟩
  rw [val_shift inside]
  by_cases same : k = i
  · subst same; simp; omega
  · simp [same]

/-! ## Edges -/

theorem Edge.mem_vertices : v ∈ e.vertices ↔ v = e.tail ∨ v = e.head := by simp [Edge.vertices]

theorem Edge.subset_iff {σ : Finset (Vertex m)} : e.vertices ⊆ σ ↔ e.tail ∈ σ ∧ e.head ∈ σ := by
  simp [Edge.vertices, insert_subset_iff]

theorem Edge.head_ne_tail (e : Edge m) : e.head ≠ e.tail := shift_ne_self e.inside

theorem Edge.val_head (e : Edge m) (k : Fin 3) : (e.head k : ℕ) = e.tail k + if k = e.dir then 1 else 0 :=
  val_shift e.inside k

/-- Every vertex has an edge in each direction. -/
theorem exists_edge_at [NeZero m] (v : Vertex m) (i : Fin 3) : ∃ e : Edge m, e.dir = i ∧ v ∈ e.vertices :=
  let ⟨u, inside, h⟩ := exists_tail v i
  ⟨⟨u, i, inside⟩, rfl, Edge.mem_vertices.2 h⟩

theorem Edge.coordinate (h : v ∈ e.vertices) (k : Fin 3) :
    (v k : ℕ) = e.tail k ∨ k = e.dir ∧ (v k : ℕ) = e.tail k + 1 := by
  have := e.val_head k
  rcases Edge.mem_vertices.1 h with rfl | rfl <;> grind

/-- The only edge that contains an edge is the edge itself. -/
theorem Edge.eq_of_subset {e' : Edge m} (h : e.vertices ⊆ e'.vertices) : e = e' := by
  have tail := Edge.coordinate (Edge.subset_iff.1 h).1
  have head := Edge.coordinate (Edge.subset_iff.1 h).2 e.dir
  rw [e.val_head, ite_eq_left rfl] at head
  have along := tail e.dir
  refine Edge.ext (funext fun k => ?_) (by omega)
  obtain rfl | ne := eq_or_ne k e.dir
  · omega
  · have := tail k; omega

/-- A vertex lies in at most 6 edges. -/
theorem card_edges_at_vertex (v : Vertex m) : Fintype.card {e : Edge m // {v} ⊆ e.vertices} ≤ 6 := by
  refine (Fintype.card_le_of_injective (fun e => (e.1.dir, decide (v e.1.dir = e.1.tail e.1.dir))) ?_).trans (by simp)
  rintro ⟨e, h⟩ ⟨e', h'⟩ same
  simp only [Prod.mk.injEq, decide_eq_decide] at same
  refine Subtype.ext (Edge.ext (funext fun k => ?_) same.1)
  have := Edge.coordinate (singleton_subset_iff.1 h) k
  have := Edge.coordinate (singleton_subset_iff.1 h') k
  show e.tail k = e'.tail k
  grind

/-! ## Faces -/

theorem Face.coordinate (h : v ∈ f.vertices) (k : Fin 3) :
    (v k : ℕ) = f.corner k ∨ (k = f.i ∨ k = f.j) ∧ (v k : ℕ) = f.corner k + 1 := by
  have := f.lt.ne
  have := val_shift f.inside.1 k
  have := val_shift f.inside.2 k
  have := val_shift (v := shift f.corner f.i) (i := f.j) (by rw [shift_of_ne _ f.lt.ne']; exact f.inside.2) k
  simp only [Face.vertices, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> grind

/-- A face through `v` is determined by its two directions and by the side of `v` on which it lies in each. -/
theorem Face.ext_of_mem {f' : Face m} (h : v ∈ f.vertices) (h' : v ∈ f'.vertices) (hi : f.i = f'.i) (hj : f.j = f'.j)
    (sides : (v f.i = f.corner f.i ↔ v f'.i = f'.corner f'.i) ∧ (v f.j = f.corner f.j ↔ v f'.j = f'.corner f'.j)) :
    f = f' := by
  refine Face.ext (funext fun k => ?_) hi hj
  have := Face.coordinate h k
  have := Face.coordinate h' k
  grind

/-- A vertex lies in at most 12 faces. -/
theorem card_faces_at_vertex (v : Vertex m) : Fintype.card {f : Face m // {v} ⊆ f.vertices} ≤ 12 := by
  refine (Fintype.card_le_of_injective (fun f =>
    (f.1.i + f.1.j, decide (v f.1.i = f.1.corner f.1.i), decide (v f.1.j = f.1.corner f.1.j))) ?_).trans (by simp)
  rintro ⟨f, h⟩ ⟨f', h'⟩ same
  simp only [Prod.mk.injEq, decide_eq_decide] at same
  have directions : ∀ i j i' j' : Fin 3, i < j → i' < j' → i + j = i' + j' → i = i' ∧ j = j' := by decide
  obtain ⟨hi, hj⟩ := directions _ _ _ _ f.lt f'.lt same.1
  exact Subtype.ext (Face.ext_of_mem (singleton_subset_iff.1 h) (singleton_subset_iff.1 h') hi hj same.2)

theorem Face.of_edge_subset (h : e.vertices ⊆ f.vertices) :
    (e.dir = f.i ∨ e.dir = f.j) ∧ e.tail e.dir = f.corner e.dir := by
  have := Face.coordinate (Edge.subset_iff.1 h).1 e.dir
  have := Face.coordinate (Edge.subset_iff.1 h).2 e.dir
  have := e.val_head e.dir
  grind

/-- An edge lies in at most 4 faces. -/
theorem card_faces_at_edge (e : Edge m) : Fintype.card {f : Face m // e.vertices ⊆ f.vertices} ≤ 4 := by
  refine (Fintype.card_le_of_injective (fun f => (decide (f.1.i = e.dir + 1 ∨ f.1.j = e.dir + 1),
    decide (e.tail f.1.i = f.1.corner f.1.i ∧ e.tail f.1.j = f.1.corner f.1.j))) ?_).trans (by simp)
  rintro ⟨f, h⟩ ⟨f', h'⟩ same
  simp only [Prod.mk.injEq, decide_eq_decide] at same
  obtain ⟨along, side⟩ := Face.of_edge_subset h
  obtain ⟨along', side'⟩ := Face.of_edge_subset h'
  obtain ⟨hi, hj⟩ : f.i = f'.i ∧ f.j = f'.j := by have := f.lt; have := f'.lt; have := same.1; omega
  refine Subtype.ext (Face.ext_of_mem (Edge.subset_iff.1 h).1 (Edge.subset_iff.1 h').1 hi hj ?_)
  have sides := same.2
  clear same
  grind

end Choiceless
