import ThreeXors.Compression.NoiseSpaces.GridOperations

/-! # Term widths of grids

Lemmas 24.10, 24.12 and 24.13. A grid keeps its term width (`Valid`) when a list is deleted or a term from the right
pool is pushed (`Valid.push`). Merging adds the widths, if the two grids fit one label, are aligned and agree in grades
(`Valid.merge`). A literal that a grid leaves unused conflicts with none of its literals (`Valid.not_clash`). The file
ends with the basic facts on filters (`Cut`), contents and tags. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Finset Pke.Keys

variable {p : Consts} {Nd : Type} {C : Codes} {x y : Grid p Nd C} {f h : Fam p.R} {t : Finset (Lit Nd C)} {d : ℕ}

namespace Palette

variable {L : Palette p Nd C} {c c' : Bool} {m m' i : ℕ} {ω : C.Label} {l l' : Lit Nd C}

/-- Literals that conflict have the same source, and so the same color. -/
theorem litColor_eq_of_clash (e : l.Clash l') : L.litColor l = L.litColor l' := by
  rw [litColor, litColor, source_eq_of_clash e]

/-- A source belongs to at most one sheet. -/
theorem Chain.eq {v : Src C} (h : L.Chain c v) (h' : L.Chain c' v) : c = c' := by
  obtain ⟨f, q, e⟩ := h
  obtain ⟨f', q', e'⟩ := h'
  exact congrArg Prod.fst (Option.some.inj (e.symm.trans e'))

theorem colored_iff : L.Colored c l ↔ ∃ v, source l = some v ∧ L.Chain c v := by
  cases e : source l <;> simp [Colored, Chain, litColor, e]

theorem Allowed.colored {q : ℕ} (h : L.Allowed c f q d l) : L.Colored c l := by
  rcases h with h | ⟨-, f', q', -, h⟩ | ⟨-, -, -, h⟩ <;> exact ⟨_, _, h⟩

/-- The grade matters only on the track of the inputs. -/
theorem Allowed.of_ne_inp {q d' : ℕ} (h : L.Allowed c f q d l) (ne : f ≠ .inp) : L.Allowed c f q d' l :=
  h.imp_right (.imp_right fun e => absurd e.2.1 ne)

theorem allowed_congr {q d' : ℕ} (e : f = .inp → d = d') : L.Allowed c f q d ≤ L.Allowed c f q d' := fun _ h =>
  if ne : f = .inp then e ne ▸ h else h.of_ne_inp ne

@[simp] theorem litColor_node (ν : Nd) : L.litColor (.node ν) = none := rfl

theorem mem_posOf {q : ℕ} : l ∈ L.posOf c f q t ↔ l ∈ t ∧ (q = 1 ∨ L.litColor l = some (c, f, q)) := by
  classical exact mem_filter

theorem posOf_subset {q : ℕ} : L.posOf c f q t ⊆ t := fun _ h => (mem_posOf.1 h).1

@[simp] theorem posOf_one : L.posOf c f 1 t = t := by ext; simp [mem_posOf]

theorem mem_pos : l ∈ L.pos c x ↔ ∃ f, ∃ q : p.Ix, l ∈ x.term f q ∧ (q.1 = 1 ∨ L.litColor l = some (c, f, q.1)) := by
  simp [pos, mem_posOf]

@[simp] theorem pos_empty : L.pos c .empty = ∅ := by ext; simp [mem_pos, Grid.empty]

/-- A nonempty term has one of the indices of its list. -/
theorem Valid.isListIndex_of_mem (h : L.Valid c m x) {q : p.Ix} (e : l ∈ x.term f q) : IsListIndex (x.len f) q := by
  by_contra ne
  simp [h.off f q ne] at e

theorem Valid.term_eq_empty (h : L.Valid c m x) (e : x.len f = 0) (q : p.Ix) : x.term f q = ∅ :=
  h.off f q (e ▸ not_isListIndex_zero)

/-- A grid without a list of the inputs has all grades 0. -/
theorem Valid.dep_eq_zero (h : L.Valid c m x) (e : x.len .inp = 0) (q : p.Ix) : x.dep q = 0 :=
  (h.dep_lt q).resolve_right fun s => not_isListIndex_zero (e ▸ s.1)

theorem valid_empty : L.Valid c m .empty :=
  ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_ne_one, fun _ _ _ => rfl, fun _ _ => .empty, fun _ => .inl rfl⟩

theorem fits_empty : L.Fits c ω .empty := by simp [Fits]

theorem Valid.mono (h : L.Valid c m x) (le : m ≤ m') : L.Valid c m' x :=
  { h with fresh := fun f q => (h.fresh f q).mono le_rfl le }

/-- Deleting a list preserves the term width. -/
theorem Valid.drop (h : L.Valid c m x) (f : Fam p.R) : L.Valid c m (x.drop f) where
  len_le g := by
    have := h.len_le g
    simp only [Grid.drop]
    split_ifs <;> omega
  len_ne g := by
    have := h.len_ne g
    simp only [Grid.drop]
    split_ifs <;> omega
  off g q := by
    by_cases e : g = f
    · simp [Grid.drop, e]
    · simpa [Grid.drop, e] using h.off g q
  fresh g q := by
    by_cases e : g = f
    · simpa [Grid.drop, e] using Fresh.empty
    · simp only [Grid.drop, e, ite_false]
      exact (h.fresh g q).mono (allowed_congr fun i => (ite_eq_right fun j => e (i.trans j.symm)).symm) le_rfl
  dep_lt q := by
    by_cases e : f = .inp
    · simp [Grid.drop, e]
    · simpa [Grid.drop, e, Ne.symm e] using h.dep_lt q

theorem pos_drop_subset : L.pos c (x.drop f) ⊆ L.pos c x := fun l hl => by
  obtain ⟨g, q, m, e⟩ := mem_pos.1 hl
  by_cases ne : g = f
  · simp [Grid.drop, ne] at m
  · exact mem_pos.2 ⟨g, q, by simpa [Grid.drop, ne] using m, e⟩

theorem pos_merge : L.pos c (x.merge y) = L.pos c x ∪ L.pos c y := by
  ext l
  simp only [mem_pos, Grid.term_merge, mem_union, or_and_right, exists_or]

theorem Fits.merge (h : L.Fits c ω x) (h' : L.Fits c ω y) : L.Fits c ω (x.merge y) :=
  fun l hl => (mem_union.1 (pos_merge ▸ hl)).elim (h l) (h' l)

/-- Lemma 24.12(a): a merge fits the labels that both grids fit. -/
theorem fits_merge : L.Fits c ω (x.merge y) ↔ L.Fits c ω x ∧ L.Fits c ω y :=
  ⟨fun h => ⟨fun l hl => h l (pos_merge ▸ mem_union_left _ hl), fun l hl => h l (pos_merge ▸ mem_union_right _ hl)⟩,
    fun h => h.1.merge h.2⟩

/-- If two grids fit one label, then their terms at the same track and index do not conflict. Of two literals of one
color, either both are satisfied by the label or both are marks. -/
theorem Valid.not_clash_of_fits (hx : L.Valid c m x) (hy : L.Valid c m' y) (fx : L.Fits c ω x) (fy : L.Fits c ω y)
    {q : p.Ix} (hl : l ∈ x.term f q) (hl' : l' ∈ y.term f q) : ¬l.Clash l' := fun e => by
  have col : L.litColor l = L.litColor l' := litColor_eq_of_clash e
  by_cases k : q.1 = 1 ∨ L.litColor l = some (c, f, q.1)
  · exact Lit.not_clash_of_holds (fx l (mem_pos.2 ⟨f, q, hl, k⟩)) (fy l' (mem_pos.2 ⟨f, q, hl', col ▸ k⟩)) e
  obtain ⟨ν, rfl⟩ | a | a | a := (hx.fresh f q).mem l hl
  · simp at e
  · exact k (.inr a)
  · exact k (.inl a.1)
  obtain ⟨ν, rfl⟩ | a' | a' | a' := (hy.fresh f q).mem l' hl'
  · simp at e
  · exact k (.inr (col.trans a'))
  · exact k (.inl a'.1)
  exact L.mark_not_clash l l' a.2.2.1 a'.2.2.1 e

/-- If the grids agree in grades, then each term of `x` lies in its pool for the grade of the merge. -/
private theorem Valid.fresh_merge (hx : L.Valid c m x) (hy : L.Valid c m' y) (dep : x.SameDep y) (f) (q : p.Ix) :
    Fresh (L.Allowed c f q (max (x.dep q) (y.dep q))) m (x.term f q) := by
  rcases dep with e | e | e
  · rw [← e, max_self]
    exact hx.fresh f q
  · by_cases i : f = .inp
    · rw [hx.term_eq_empty (i ▸ e)]
      exact .empty
    · exact (hx.fresh f q).mono (allowed_congr fun j => absurd j i) le_rfl
  · rw [hy.dep_eq_zero e, Nat.max_zero]
    exact hx.fresh f q

/-- **Lemma 24.12(b).** Merging adds the term widths, if the grids fit one label, are aligned and agree in grades. -/
theorem Valid.merge (hx : L.Valid c m x) (hy : L.Valid c m' y) (fx : L.Fits c ω x) (fy : L.Fits c ω y)
    (joins : x.Joins y) (dep : x.SameDep y) : L.Valid c (m + m') (x.merge y) where
  len_le f := max_le (hx.len_le f) (hy.len_le f)
  len_ne f := by
    have := hx.len_ne f; have := hy.len_ne f
    rw [Grid.len_merge]; omega
  off f q s := by
    have := joins f
    rw [Grid.len_merge] at s
    rw [Grid.term_merge, hx.off f q, hy.off f q, empty_union] <;> intro s' <;> have := s'.two_le
    exacts [s (by rwa [max_eq_right (by omega)]), s (by rwa [max_eq_left (by omega)])]
  fresh f q :=
    (hx.fresh_merge hy dep f q).union_of_not_clash (max_comm (y.dep q) _ ▸ hy.fresh_merge hx dep.symm f q)
      fun _ hl _ hl' => hx.not_clash_of_fits hy fx fy hl hl'
  dep_lt q := by
    have := joins .inp; have := hx.dep_lt q; have := hy.dep_lt q
    simp only [Grid.merge, IsListIndex] at *
    omega

/-- **Lemma 24.13(b).** Pushing a term from the pool of the next index preserves the term width. -/
theorem Valid.push (hx : L.Valid c m x) (le : x.len h ≤ p.R) (ht : Fresh (L.Allowed c h (x.next h) d) m t)
    (hd : d = 0 ∨ h = .inp ∧ d < x.next h) : L.Valid c m (x.push h t d) where
  len_le f := by
    have := hx.len_le f; have := p.le_R
    simp only [Grid.push, Grid.next]
    split_ifs <;> omega
  len_ne f := by
    have := hx.len_ne f
    simp only [Grid.push, Grid.next]
    split_ifs <;> omega
  -- The list loses only the index 1, whose term is removed.
  off f q s := by
    by_cases e : f = h
    · subst e
      rw [Grid.len_push_self] at s
      have ne : q.1 ≠ x.next f := fun e => s (e ▸ Grid.isListIndex_next)
      by_cases one : q.1 = 1
      · simp only [Grid.push, ne, and_false, ite_false, eq_true one, and_self, ite_true]
      · simp only [Grid.push, ne, one, and_false, ite_false]
        exact hx.off f q (by simp only [IsListIndex, Grid.next] at *; omega)
    · rw [Grid.term_push_of_ne e]
      exact hx.off f q (Grid.len_push_of_ne e ▸ s)
  -- The only grade that can change is that of the new term.
  fresh f q := by
    by_cases e : f = h
    · subst e
      by_cases ne : q.1 = x.next f
      · rw [Grid.term_push_next ne, ne]
        exact ht.mono (allowed_congr fun i => by simp [Grid.push, i, i ▸ ne]) le_rfl
      · simp only [Grid.push, ne, and_false, ite_false]
        split_ifs
        exacts [.empty, hx.fresh f q]
    · rw [Grid.term_push_of_ne e]
      exact (hx.fresh f q).mono (allowed_congr fun i => by simp [Grid.push, i ▸ Ne.symm e]) le_rfl
  dep_lt q := by
    have := hx.dep_lt q
    by_cases e : h = .inp
    · subst e
      simp only [Grid.push, Grid.next, IsListIndex, true_and, ite_true] at *
      split_ifs <;> omega
    · simpa [Grid.push, e, Ne.symm e] using this

private theorem mem_pos_push (hl : l ∈ L.pos c (x.push h t d)) : l ∈ L.pos c (x.drop h) ∨
    l ∈ L.posOf c h (x.next h) t ∨ l ∈ L.pos c x ∧ ∃ q : p.Ix, q.1 ≠ 1 ∧ l ∈ x.term h q := by
  obtain ⟨f, q, m, k⟩ := mem_pos.1 hl
  by_cases e : f = h
  · subst e
    by_cases ne : q.1 = x.next f
    · exact .inr (.inl (mem_posOf.2 ⟨by rwa [Grid.term_push_next ne] at m, ne ▸ k⟩))
    · have : q.1 ≠ 1 ∧ l ∈ x.term f q := by by_cases one : q.1 = 1 <;> simp_all [Grid.push]
      exact .inr (.inr ⟨mem_pos.2 ⟨f, q, this.2, k⟩, q, this⟩)
  · exact .inl (mem_pos.2 ⟨f, q, by simpa [Grid.drop, Grid.push, e] using m, k⟩)

/-- Lemma 24.13(c): a push asks nothing more of a label than the new term does. -/
theorem pos_push_subset_union : L.pos c (x.push h t d) ⊆ L.pos c x ∪ L.posOf c h (x.next h) t := fun l hl => by
  rcases mem_pos_push hl with k | k | k
  exacts [mem_union_left _ (pos_drop_subset k), mem_union_right _ k, mem_union_left _ k.1]

theorem Fits.push (fx : L.Fits c ω x) (ht : ∀ l ∈ L.posOf c h (x.next h) t, l.Holds ω) : L.Fits c ω (x.push h t d) :=
  fun l hl => (mem_union.1 (pos_push_subset_union hl)).elim (fx l) (ht l)

/-- Lemma 24.10(c): a label has to satisfy only a bounded number of literals to fit a grid. -/
theorem card_pos_le (h : L.Valid c m x) : #(L.pos c x) ≤ Fintype.card (Fam p.R) * (p.R + 1) * m := by
  refine (card_biUnion_le_card_mul _ _ m fun a _ => ?_).trans_eq (by simp)
  exact (card_le_card posOf_subset).trans (h.fresh ..).card_le

theorem Fits.noClash (h : L.Fits c ω x) : NoClash (L.pos c x) := noClash_iff_exists_label.2 ⟨ω, h⟩

/-- A grid fits some label if and only if pos(x) is consistent. -/
theorem exists_fits_iff : (∃ ω, L.Fits c ω x) ↔ NoClash (L.pos c x) := noClash_iff_exists_label.symm

/-- **Lemma 24.10(c).** A literal that is unused by a grid conflicts with no literal of the grid, not even with a
mark. -/
theorem Valid.not_clash (hx : L.Valid c m x) (h : L.Unused c x l) {q : p.Ix} (h' : l' ∈ x.term f q) :
    ¬l.Clash l' := fun e => by
  -- The two literals would have the same color.
  obtain ⟨g, r, col, unused⟩ := h
  rw [litColor_eq_of_clash e] at col
  have s := hx.isListIndex_of_mem h'
  -- But the grid uses that color, in each of the cases (Own color), (Upper color) and (Mark).
  obtain ⟨ν, rfl⟩ | a | ⟨one, g', r', above, a⟩ | ⟨-, rfl, -, a⟩ := (hx.fresh f q).mem l' h'
  · simp at e
  all_goals obtain ⟨-, rfl, rfl⟩ := by simpa only [Option.some.injEq, Prod.mk.injEq] using col.symm.trans a
  · exact unused (.inl s.lt)
  · exact unused (.inr ⟨f, by rw [IsListIndex] at s; omega, above⟩)
  · exact unused (.inl (by have := hx.dep_lt q; have := s.lt; omega))

/-- Lemma 24.13(d) for one grid: a term of unused literals is consistent with pos(x). -/
theorem Valid.noClash_union (hx : L.Valid c m x) (fx : L.Fits c ω x) (ht : Fresh (L.Unused c x) m' t) :
    NoClash (t ∪ L.pos c x) := by
  refine Keys.noClash_union.2 ⟨ht.noClash, fx.noClash, fun l hl l' hl' => ?_⟩
  obtain ⟨f, q, m, -⟩ := mem_pos.1 hl'
  obtain ⟨ν, rfl⟩ | u := ht.mem l hl
  exacts [by simp, hx.not_clash u m]

/-- Lemma 24.10(a): the empty grid is a filter. It is also a tag of every track, and an output grid. -/
theorem cut_empty : L.Cut c h i m .empty := ⟨valid_empty, fun _ => .inl rfl⟩

theorem tagOf_empty : L.TagOf c h .empty := .inl cut_empty

theorem output_empty : L.Output c .empty := ⟨valid_empty, fun _ => .inl rfl⟩

theorem Cut.full (hx : L.Cut c h i m x) : x.Full := fun f => (hx.cut f).imp_right And.left

theorem Cut.len_eq_zero (hx : L.Cut c h i m x) (e : ¬f.Below h i) : x.len f = 0 :=
  (hx.cut f).resolve_right fun k => e k.2

theorem Cut.len_self (hx : L.Cut c h i m x) : x.len h = 0 := hx.len_eq_zero Fam.not_below_self

theorem Cut.len_inp (hx : L.Cut c h i m x) : x.len .inp = 0 := hx.len_eq_zero Fam.not_inp_below

theorem Cut.mono {i' : ℕ} (hx : L.Cut c h i m x) (le : i ≤ i') (le' : m ≤ m') : L.Cut c h i' m' x :=
  ⟨hx.valid.mono le', fun f => (hx.cut f).imp_right (.imp_right (·.mono le))⟩

theorem Content.len_eq_zero (hx : L.Content c h i x) (ne : f ≠ h) (e : ¬f.Below h i) : x.len f = 0 :=
  (hx.cut f ne).resolve_right fun k => e k.2

theorem Content.le (hx : L.Content c h i x) : i ≤ p.R + 1 := hx.len ▸ hx.valid.len_le h

theorem Content.valid_wt (hx : L.Content c h i x) : L.Valid c p.wt x := hx.valid.mono (p.W_le h i hx.le)

/-- A final content is an output grid. -/
theorem Content.output (hx : L.Content c h (p.R + 1) x) : L.Output c x :=
  ⟨hx.valid_wt, fun f => if e : f = h then .inr (e ▸ hx.len) else (hx.cut f e).imp_right And.left⟩

theorem TagOf.valid (hx : L.TagOf c h x) : L.Valid c p.wt x := by
  obtain hx | ⟨j, q, -, hx⟩ := hx
  exacts [hx.valid, hx.content.valid_wt]

/-- Lemma 24.10(d): contents of one track and pass are aligned. -/
theorem Content.joins (hx : L.Content c h i x) (hy : L.Content c h i y) : x.Joins y := fun f =>
  if e : f = h then .inl (e ▸ hx.len.trans hy.len.symm) else by have := hx.cut f e; have := hy.cut f e; omega

/-- A tag of a track has no list of that track. -/
theorem TagOf.len_self (hx : L.TagOf c h x) : x.len h = 0 := by
  obtain hx | ⟨j, q, rfl, hx⟩ := hx
  · exact hx.len_self
  · exact (Grid.len_drop_of_ne (by simp)).symm.trans (hx.cut.len_eq_zero (lt_irrefl _))

/-- Any two tags of a track are aligned. -/
theorem TagOf.joins (hx : L.TagOf c h x) (hy : L.TagOf c h y) : x.Joins y := by
  obtain hx | ⟨j, q, rfl, hx⟩ := hx <;> obtain hy | ⟨j', q', e, hy⟩ := hy
  · exact hx.full.joins hy.full
  · exact fun f => .inr (.inl (hx.len_eq_zero (e ▸ Fam.not_below_tree)))
  · exact fun f => .inr (.inr (hy.len_eq_zero Fam.not_below_tree))
  · cases e
    exact hx.content.joins hy.content

/-- The contents of a track are aligned with its tags. -/
theorem Content.joins_tagOf (hx : L.Content c h i x) (hy : L.TagOf c h y) : x.Joins y := fun f => by
  by_cases e : f = h
  · exact .inr (.inr (e ▸ hy.len_self))
  obtain hy | ⟨j, q, rfl, -⟩ := hy
  · have := hx.cut f e; have := hy.full f; omega
  · exact .inr (.inl (hx.len_eq_zero e Fam.not_below_tree))

/-- A tag of a track uses no color of that track. -/
theorem TagOf.not_uses (hx : L.TagOf c h x) (q : ℕ) (_ne : h ≠ .item) : ¬x.Uses h q := by
  have := p.le_R
  rintro (lt | ⟨g, two, above⟩)
  · exact Nat.not_lt_zero _ (hx.len_self ▸ lt)
  obtain hx | ⟨j, r, rfl, hx⟩ := hx
  · have := hx.full g; omega
  · have := hx.content.cut g (by rintro rfl; exact above); omega

end Palette

end Pke.IndependentFactors
