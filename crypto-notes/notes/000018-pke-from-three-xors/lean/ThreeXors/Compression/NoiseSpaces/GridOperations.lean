import ThreeXors.Compression.NoiseSpaces.TracksColorsAndGrids

/-! # Operations on grids

What merging, deleting a list and pushing a term (Definition 24.8) do to the passes and the set of a grid. The merge of
two aligned grids lies inside both (`set_merge_subset`, Lemma 24.12(a)). Pushing a term adds at most its set, cut by the
other lists (`set_push_subset`, Lemma 24.13(a)). The file begins with facts on tracks from Lemma 24.4. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Finset Pke.Keys

variable {p : Consts} {Nd : Type} {C : Codes} {x y : Grid p Nd C} {f h : Fam p.R} {t : Finset (Lit Nd C)} {d : ℕ}

theorem IsListIndex.lt {i q : ℕ} (h : IsListIndex i q) : q < i := by rw [IsListIndex] at h; omega

theorem IsListIndex.two_le {i q : ℕ} (h : IsListIndex i q) : 2 ≤ i := by rw [IsListIndex] at h; omega

@[simp] theorem not_isListIndex_zero {q : ℕ} : ¬IsListIndex 0 q := fun h => Nat.not_lt_zero _ h.lt

namespace Fam

variable {R i i' : ℕ} {f h : Fam R}

theorem Below.mono (e : f.Below h i) (le : i ≤ i') : f.Below h i' := by
  cases f <;> cases h <;> simp only [Below] at e ⊢
  omega

theorem not_below_self : ¬h.Below h i := by cases h <;> simp [Below]

theorem not_above_self : ¬h.Above h := by cases h <;> simp [Above]

theorem not_inp_below : ¬inp.Below h i := by cases h <;> simp [Below]

theorem not_below_tree {j q} : ¬f.Below (tree j q) i := by cases f <;> simp [Below]

theorem Above.not_below (e : f.Above h) : ¬f.Below h i := by cases f <;> cases h <;> simp_all [Above, Below]

end Fam

namespace Grid

@[simp] theorem len_empty : (empty : Grid p Nd C).len f = 0 := rfl

@[simp] theorem len_merge : (x.merge y).len f = max (x.len f) (y.len f) := rfl

@[simp] theorem term_merge {q : p.Ix} : (x.merge y).term f q = x.term f q ∪ y.term f q := rfl

@[simp] theorem len_drop_self : (x.drop h).len h = 0 := ite_eq_left rfl

theorem len_drop_of_ne (e : f ≠ h) : (x.drop h).len f = x.len f := ite_eq_right e

@[simp] theorem len_push_self : (x.push h t d).len h = x.next h + 1 := ite_eq_left rfl

theorem len_push_of_ne (e : f ≠ h) : (x.push h t d).len f = x.len f := ite_eq_right e

theorem term_push_of_ne (e : f ≠ h) (q : p.Ix) : (x.push h t d).term f q = x.term f q := by simp [push, e]

theorem term_push_next {q : p.Ix} (e : q.1 = x.next h) : (x.push h t d).term h q = t := by simp [push, e]

theorem term_push_of_lt {q : p.Ix} (two : 2 ≤ q.1) (lt : q.1 < x.len h) : (x.push h t d).term h q = x.term h q := by
  have : q.1 ≠ x.next h ∧ q.1 ≠ 1 := by rw [next]; omega
  simp [push, this]

theorem next_of_len_eq_zero (e : x.len h = 0) : x.next h = 1 := by rw [next]; omega

/-- A term that has just been pushed belongs to its list. -/
theorem isListIndex_next : IsListIndex (x.next h + 1) (x.next h) := by rw [IsListIndex, next]; omega

variable {X : Type} [Fintype X] [DecidableEq X] {σ : System Nd C X} {a : X}

theorem mem_row : a ∈ x.row σ f ↔ x.len f = 0 ∨ ∃ q : p.Ix, IsListIndex (x.len f) q ∧ a ∈ σ.meet (x.term f q) := by
  rw [row]
  split_ifs with e
  · simp [e]
  · simp [e, mem_sup]

theorem mem_set : a ∈ x.set σ ↔ ∀ f, x.len f = 0 ∨ ∃ q : p.Ix, IsListIndex (x.len f) q ∧ a ∈ σ.meet (x.term f q) := by
  rw [← singleton_subset_iff, set, Finset.le_inf_iff]
  simp [mem_row]

@[simp] theorem set_empty : (empty : Grid p Nd C).set σ = univ :=
  eq_univ_of_forall fun _ => mem_set.2 fun _ => .inl rfl

/-- Lemma 24.10(b): a term that includes one term of each list lies inside the grid. -/
theorem meet_subset_set (h : ∀ f, x.len f = 0 ∨ ∃ q : p.Ix, IsListIndex (x.len f) q ∧ x.term f q ⊆ t) :
    σ.meet t ⊆ x.set σ := fun _ ha =>
  mem_set.2 fun f => (h f).imp_right fun ⟨q, s, e⟩ => ⟨q, s, System.meet_antitone e ha⟩

theorem merge_comm (x y : Grid p Nd C) : x.merge y = y.merge x := by
  simp only [merge, max_comm, union_comm]

@[simp] theorem merge_empty : x.merge empty = x := by simp [merge, empty]

@[simp] theorem empty_merge : empty.merge x = x := by simp [merge, empty]

theorem Joins.symm (h : x.Joins y) : y.Joins x := fun f => by have := h f; omega

theorem set_merge_subset_left (h : x.Joins y) : (x.merge y).set σ ⊆ x.set σ := fun a ha => by
  refine mem_set.2 fun f => or_iff_not_imp_left.2 fun ne => ?_
  have e : (x.merge y).len f = x.len f := by have := h f; rw [len_merge]; omega
  obtain ⟨q, s, m⟩ := (mem_set.1 ha f).resolve_left (e ▸ ne)
  exact ⟨q, e ▸ s, System.meet_antitone subset_union_left m⟩

/-- **Lemma 24.12(a).** The merge of two aligned grids lies inside both. -/
theorem set_merge_subset (h : x.Joins y) : (x.merge y).set σ ⊆ x.set σ ∩ y.set σ :=
  subset_inter (set_merge_subset_left h) (merge_comm x y ▸ set_merge_subset_left h.symm)

theorem mem_set_drop :
    a ∈ (x.drop h).set σ ↔ ∀ f ≠ h, x.len f = 0 ∨ ∃ q : p.Ix, IsListIndex (x.len f) q ∧ a ∈ σ.meet (x.term f q) := by
  refine mem_set.trans (forall_congr' fun f => ?_)
  by_cases e : f = h <;> simp [drop, e]

/-- The set of a grid is the intersection of the set of one list with the set of the remaining lists. -/
theorem mem_set_iff_drop (h : Fam p.R) : a ∈ x.set σ ↔ a ∈ x.row σ h ∧ a ∈ (x.drop h).set σ := by
  rw [mem_set, mem_set_drop, mem_row]
  exact ⟨fun e => ⟨e h, fun f _ => e f⟩, fun e f => if c : f = h then c ▸ e.1 else e.2 f c⟩

theorem set_subset_drop : x.set σ ⊆ (x.drop h).set σ := fun _ ha => ((mem_set_iff_drop h).1 ha).2

/-- Pushing a term leaves the other lists alone. -/
theorem drop_push : (x.push h t d).drop h = x.drop h := by
  ext1
  · funext f; by_cases e : f = h <;> simp [drop, push, e]
  · funext f q; by_cases e : f = h <;> simp [drop, push, e]
  · funext q; by_cases e : h = .inp <;> simp [drop, push, e]

theorem drop_merge : (x.merge y).drop h = (x.drop h).merge (y.drop h) := by
  ext1
  · funext f; by_cases e : f = h <;> simp [drop, merge, e]
  · funext f q; by_cases e : f = h <;> simp [drop, merge, e]
  · funext q; by_cases e : h = .inp <;> simp [drop, merge, e]

/-- After a push, a list consists of the new term, if there was room for it, and the old terms of index at least 2. -/
theorem mem_row_push : a ∈ (x.push h t d).row σ h ↔ x.len h ≤ p.R ∧ a ∈ σ.meet t ∨
    ∃ q : p.Ix, 2 ≤ q.1 ∧ q.1 < x.len h ∧ a ∈ σ.meet (x.term h q) := by
  have := p.le_R
  rw [mem_row, len_push_self, or_iff_right (Nat.succ_ne_zero _)]
  constructor
  · rintro ⟨q, s, m⟩
    have := q.2
    by_cases e : q.1 = x.next h
    · exact .inl ⟨by rw [next] at e; omega, by simpa [push, e] using m⟩
    · have : 2 ≤ q.1 ∧ q.1 < x.len h := by simp only [IsListIndex, next] at s e; omega
      exact .inr ⟨q, this.1, this.2, by rwa [term_push_of_lt this.1 this.2] at m⟩
  · rintro (⟨le, m⟩ | ⟨q, two, lt, m⟩)
    · exact ⟨⟨x.next h, by rw [next]; omega⟩, isListIndex_next, by simpa [push] using m⟩
    · exact ⟨q, .inr ⟨two, by rw [next]; omega⟩, by rwa [term_push_of_lt two lt]⟩

theorem mem_set_push : a ∈ (x.push h t d).set σ ↔ (x.len h ≤ p.R ∧ a ∈ σ.meet t ∨
    ∃ q : p.Ix, 2 ≤ q.1 ∧ q.1 < x.len h ∧ a ∈ σ.meet (x.term h q)) ∧ a ∈ (x.drop h).set σ := by
  rw [mem_set_iff_drop h, mem_row_push, drop_push]

/-- Lemma 24.13(a): up to pass 2, the new term replaces the whole list. -/
theorem set_push_of_len_le_two (e : x.len h ≤ 2) : (x.push h t d).set σ = σ.meet t ∩ (x.drop h).set σ := by
  have := p.le_R
  ext a
  rw [mem_set_push, mem_inter, or_iff_left (by omega), and_iff_right (show x.len h ≤ p.R by omega)]

theorem set_drop_of_len_eq_zero (e : x.len h = 0) : (x.drop h).set σ = x.set σ := by
  ext a
  rw [mem_set_iff_drop (x := x) h, mem_row, and_iff_right (.inl e)]

/-- **Lemma 24.13(a).** Pushing a term adds to a grid at most the set of that term, cut by the other lists. -/
theorem set_push_subset : (x.push h t d).set σ ⊆ x.set σ ∪ σ.meet t ∩ (x.drop h).set σ := fun a ha => by
  obtain ⟨⟨-, m⟩ | ⟨q, two, lt, m⟩, r⟩ := mem_set_push.1 ha
  · exact mem_union_right _ (mem_inter.2 ⟨m, r⟩)
  · exact mem_union_left _ ((mem_set_iff_drop h).2 ⟨mem_row.2 (.inr ⟨q, .inr ⟨two, lt⟩, m⟩), r⟩)

theorem Joins.refl (x : Grid p Nd C) : x.Joins x := fun _ => .inl rfl

theorem Joins.merge {z : Grid p Nd C} (h : x.Joins z) (h' : y.Joins z) (e : x.Joins y) : (x.merge y).Joins z :=
  fun f => by
    have := h f; have := h' f; have := e f
    rw [len_merge]; omega

theorem SameDep.symm (h : x.SameDep y) : y.SameDep x := by
  rcases h with h | h | h
  exacts [.inl h.symm, .inr (.inr h), .inr (.inl h)]

/-- Any two full grids are aligned. -/
theorem Full.joins (h : x.Full) (h' : y.Full) : x.Joins y := fun f => by
  have := h f; have := h' f; omega

theorem Full.merge (h : x.Full) (h' : y.Full) : (x.merge y).Full := fun f => by
  have := h f; have := h' f
  rw [len_merge]; omega

end Grid

end Pke.IndependentFactors
