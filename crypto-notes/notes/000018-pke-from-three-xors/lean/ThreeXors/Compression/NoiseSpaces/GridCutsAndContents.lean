import ThreeXors.Compression.NoiseSpaces.ValidGrids

/-! # Closure of the grids

Lemmas 24.11 and 24.14. Filters, contents, tags and output grids are closed under pushing and merging, as far as the
term widths allow. In particular, pushing a term onto a content gives a content of the next pass (`Valid.content_push`).
We first follow the shapes of the grids, which concern only the passes of their lists, and then add the term widths. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Finset Pke.Keys

variable {p : Consts} {Nd : Type} {C : Codes} {x y z : Grid p Nd C} {f h : Fam p.R} {t : Finset (Lit Nd C)}
  {d i i' j : ℕ}

namespace Grid

/-- The grid has filter shape `(h, i)` (Definition 24.9): each list is absent, or is finished and has a track below `h`
at `i`. -/
def CutLen (x : Grid p Nd C) (h : Fam p.R) (i : ℕ) : Prop :=
  ∀ f, x.len f = 0 ∨ x.len f = p.R + 1 ∧ f.Below h i

/-- The grid has content shape `(h, i)`: the list of `h` has the pass `i ≥ 2`, and the other lists have filter shape. -/
structure ContentLen (x : Grid p Nd C) (h : Fam p.R) (i : ℕ) : Prop where
  two_le : 2 ≤ i
  len : x.len h = i
  cut : ∀ f, f ≠ h → x.len f = 0 ∨ x.len f = p.R + 1 ∧ f.Below h i

theorem CutLen.full (hx : x.CutLen h i) : x.Full := fun f => (hx f).imp_right And.left

theorem CutLen.mono (hx : x.CutLen h i) (le : i ≤ i') : x.CutLen h i' :=
  fun f => (hx f).imp_right (.imp_right (·.mono le))

theorem CutLen.len_self (hx : x.CutLen h i) : x.len h = 0 := (hx h).resolve_right fun e => Fam.not_below_self e.2

theorem CutLen.len_inp (hx : x.CutLen h i) : x.len .inp = 0 := (hx _).resolve_right fun e => Fam.not_inp_below e.2

theorem CutLen.next (hx : x.CutLen h i) : x.next h = 1 := next_of_len_eq_zero hx.len_self

private theorem max_cases {a b n : ℕ} {P : Prop} (ha : a = 0 ∨ a = n ∧ P) (hb : b = 0 ∨ b = n ∧ P) :
    max a b = 0 ∨ max a b = n ∧ P := by
  rcases ha with rfl | ⟨rfl, e⟩ <;> rcases hb with rfl | ⟨rfl, e⟩ <;> simp [*]

/-- Lemma 24.11(a): merging preserves filter shape. -/
theorem CutLen.merge (hx : x.CutLen h i) (hy : y.CutLen h i) : (x.merge y).CutLen h i :=
  fun f => max_cases (hx f) (hy f)

/-- Lemma 24.11(b): pushing a first term turns filter shape into content shape of pass 2. -/
theorem CutLen.push (hx : x.CutLen h i) (le : i ≤ 2) : (x.push h t d).ContentLen h 2 :=
  ⟨le_rfl, by rw [len_push_self, hx.next], fun f e => by rw [len_push_of_ne e]; exact hx.mono le f⟩

/-- Lemma 24.10(e): a grid of filter shape uses no color near its track. -/
theorem CutLen.not_uses (hx : x.CutLen h i) (e : f = h ∨ f.Above h) (q : ℕ) : ¬x.Uses f q := by
  have := p.le_R
  rintro (lt | ⟨g, two, -⟩)
  · obtain k | k := hx f
    · omega
    · exact e.elim (fun e => Fam.not_below_self (e ▸ k.2)) fun e => e.not_below k.2
  · have := hx.full g; omega

theorem ContentLen.next (hx : x.ContentLen h i) : x.next h = i := by
  have := hx.two_le
  rw [Grid.next, hx.len]; omega

theorem ContentLen.drop (hx : x.ContentLen h i) : (x.drop h).CutLen h i := fun f =>
  if e : f = h then .inl (e ▸ len_drop_self) else by rw [len_drop_of_ne e]; exact hx.cut f e

/-- Lemma 24.10(d): grids of one content shape are aligned. -/
theorem ContentLen.joins (hx : x.ContentLen h i) (hy : y.ContentLen h i) : x.Joins y := fun f =>
  if e : f = h then .inl (e ▸ hx.len.trans hy.len.symm) else by have := hx.cut f e; have := hy.cut f e; omega

/-- They are also aligned with the grids of filter shape for the same track. -/
theorem ContentLen.joins_cut (hx : x.ContentLen h i) (hy : y.CutLen h i') : x.Joins y := fun f =>
  if e : f = h then .inr (.inr (e ▸ hy.len_self)) else by have := hx.cut f e; have := hy.full f; omega

/-- Lemma 24.11(a): merging preserves content shape. -/
theorem ContentLen.merge (hx : x.ContentLen h i) (hy : y.ContentLen h i) : (x.merge y).ContentLen h i :=
  ⟨hx.two_le, by rw [len_merge, hx.len, hy.len, max_self], fun f e => max_cases (hx.cut f e) (hy.cut f e)⟩

/-- So does merging with a grid of filter shape. -/
theorem ContentLen.merge_cut (hx : x.ContentLen h i) (hy : y.CutLen h i) : (x.merge y).ContentLen h i :=
  ⟨hx.two_le, by rw [len_merge, hx.len, hy.len_self, Nat.max_zero], fun f e => max_cases (hx.cut f e) (hy f)⟩

/-- Lemma 24.11(b): pushing a term gives the content shape of the next pass. -/
theorem ContentLen.push (hx : x.ContentLen h i) : (x.push h t d).ContentLen h (i + 1) :=
  ⟨hx.two_le.trans i.le_succ, by rw [len_push_self, hx.next], fun f e => by
    rw [len_push_of_ne e]
    exact (hx.cut f e).imp_right (.imp_right (·.mono i.le_succ))⟩

/-- Lemma 24.11(c): a final content of a track of trees has filter shape for the inputs, at the passes after its stage.
This is what lets a final table be transferred to the inputs. -/
theorem ContentLen.cutLen_inp {j q} (hx : x.ContentLen (.tree j q) (p.R + 1)) (lt : max j.1 1 < i) :
    x.CutLen .inp i := fun f =>
  if e : f = .tree j q then .inr (e ▸ ⟨hx.len, lt⟩)
  else .inl ((hx.cut f e).resolve_right fun k => Fam.not_below_tree k.2)

/-- Lemma 24.10(e): a grid of content shape uses no color of its track from the present pass on. -/
theorem ContentLen.not_uses (hx : x.ContentLen h i) {q : ℕ} (le : i ≤ q) : ¬x.Uses h q := by
  have := p.le_R
  rintro (lt | ⟨g, two, above⟩)
  · have := hx.len; omega
  · have := hx.cut g (by rintro rfl; exact Fam.not_above_self above); omega

end Grid

namespace Palette

variable {L : Palette p Nd C} {c : Bool} {m m' : ℕ} {ω : C.Label}

theorem Cut.cutLen (hx : L.Cut c h i m x) : x.CutLen h i := hx.cut

theorem Content.contentLen (hx : L.Content c h i x) : x.ContentLen h i := ⟨hx.two_le, hx.len, hx.cut⟩

theorem Valid.cut (hx : L.Valid c m x) (len : x.CutLen h i) : L.Cut c h i m x := ⟨hx, len⟩

theorem Valid.content (hx : L.Valid c m x) (len : x.ContentLen h i) (le : m ≤ p.W h i) : L.Content c h i x :=
  ⟨hx.mono le, len.two_le, len.len, len.cut⟩

/-! ## Filters -/

/-- Lemma 24.14(a): two filters that fit one label merge to a filter. -/
theorem Cut.merge (hx : L.Cut c h i m x) (hy : L.Cut c h i m' y) (fx : L.Fits c ω x) (fy : L.Fits c ω y) :
    L.Cut c h i (m + m') (x.merge y) :=
  ⟨hx.valid.merge hy.valid fx fy (hx.full.joins hy.full) (.inr (.inl hx.len_inp)), hx.cutLen.merge hy.cutLen⟩

/-! ## Contents -/

/-- **Lemma 24.14(b).** Pushing a first term onto a filter gives a content of pass 2. -/
theorem Cut.content_push (hx : L.Cut c h i m x) (le : i ≤ 2) (wt : m ≤ p.W h 2)
    (ht : Fresh (L.Allowed c h 1 0) (p.W h 2) t) : L.Content c h 2 (x.push h t 0) :=
  ((hx.valid.mono wt).push (hx.len_self ▸ Nat.zero_le _) (hx.cutLen.next ▸ ht) (.inl rfl)).content
    (hx.cutLen.push le) le_rfl

/-- **Lemma 24.14(c).** Pushing a term onto a grid of content shape gives a content of the next pass. -/
theorem Valid.content_push (hx : L.Valid c m x) (len : x.ContentLen h i) (le : i ≤ p.R) (wt : m ≤ p.W h (i + 1))
    (ht : Fresh (L.Allowed c h i d) (p.W h (i + 1)) t) (hd : d = 0 ∨ h = .inp ∧ d < i) :
    L.Content c h (i + 1) (x.push h t d) :=
  ((hx.mono wt).push (len.len ▸ le) (len.next ▸ ht) (len.next ▸ hd)).content len.push le_rfl

/-- The merge of two contents has twice their term width. -/
theorem Content.valid_merge (hx : L.Content c h i x) (hy : L.Content c h i y) (fx : L.Fits c ω x) (fy : L.Fits c ω y)
    (dep : x.SameDep y) : L.Valid c (p.W h i + p.W h i) (x.merge y) :=
  hx.valid.merge hy.valid fx fy (hx.joins hy) dep

/-- Lemma 24.14(d): two contents merge to a content, if their actual term widths leave room. -/
theorem Content.merge (hx : L.Content c h i x) (hy : L.Content c h i y) (vx : L.Valid c m x) (vy : L.Valid c m' y)
    (fx : L.Fits c ω x) (fy : L.Fits c ω y) (dep : x.SameDep y) (wt : m + m' ≤ p.W h i) :
    L.Content c h i (x.merge y) :=
  (vx.merge vy fx fy (hx.joins hy) dep).content (hx.contentLen.merge hy.contentLen) wt

/-! ## Labels that fit after a push -/

/-- Lemma 24.13(e): if a filter fits some label, then it still does after a first term is pushed. -/
theorem Cut.noClash_pos_push (hx : L.Cut c h i m x) (fx : L.Fits c ω x) (ht : Fresh (L.Allowed c h 1 d) m' t) :
    NoClash (L.pos c (x.push h t d)) := by
  refine (hx.valid.noClash_union fx (ht.mono (fun l a => ?_) le_rfl)).mono (pos_push_subset_union.trans ?_)
  · obtain a | ⟨-, f, q, above, a⟩ | a := a
    exacts [⟨h, 1, a, hx.cutLen.not_uses (.inl rfl) _⟩, ⟨f, q, a, hx.cutLen.not_uses (.inr above) _⟩, by omega]
  · exact union_subset subset_union_right (posOf_subset.trans subset_union_left)

/-- Apart from its marks, the next term of a content consists of literals that the content leaves unused. -/
theorem fresh_posOf (len : x.ContentLen h i) (ht : Fresh (L.Allowed c h i d) m' t) :
    Fresh (L.Unused c x) m' (L.posOf c h i t) :=
  { ht.subset posOf_subset with
    mem := fun _ hl =>
      .inr ⟨h, i, (mem_posOf.1 hl).2.resolve_left (by have := len.two_le; omega), len.not_uses le_rfl⟩ }

/-- Lemma 24.13(e): so if a grid of content shape fits some label, then it still does after a push. -/
theorem Valid.noClash_pos_push (hx : L.Valid c m x) (len : x.ContentLen h i) (fx : L.Fits c ω x)
    (ht : Fresh (L.Allowed c h i d) m' t) : NoClash (L.pos c (x.push h t d)) :=
  (hx.noClash_union fx (fresh_posOf len ht)).mono (pos_push_subset_union.trans (by rw [len.next, union_comm]))

/-! ## Tags -/

theorem Tag.valid (hx : L.Tag c j x) : L.Valid c p.wt x := hx.content.valid_wt

/-- Pushing a first term onto a filter of the inputs gives a tag of stage 0 or 1. -/
theorem Cut.tag_push (hx : L.Cut c .inp 1 m x) (le : j ≤ 1) (wt : m ≤ p.W .inp 2)
    (ht : Fresh (L.Allowed c .inp 1 0) (p.W .inp 2) t) : L.Tag c j (x.push .inp t 0) := by
  have k := hx.content_push (Nat.le_succ 1) wt ht
  refine ⟨by rwa [max_eq_right le], k.valid_wt.drop _, fun f => ?_⟩
  rw [max_eq_right le, Grid.drop_push]
  by_cases e : f = .inp
  · exact .inl (e ▸ Grid.len_drop_self)
  · rw [Grid.len_drop_of_ne e]
    exact hx.cut f

/-- Lemma 24.14(e): in particular this holds for the empty grid. -/
theorem tag_push_empty (le : j ≤ 1) (ht : Fresh (L.Allowed c .inp 1 0) (p.W .inp 2) t) :
    L.Tag c j (Grid.empty.push .inp t 0) := (cut_empty (m := 0)).tag_push le (Nat.zero_le _) ht

/-- Lemma 24.14(e): pushing a term in the pass `j ≥ 2` of the inputs gives a tag of stage `j`. -/
theorem Valid.tag_push (hx : L.Valid c m x) (len : x.ContentLen .inp j) (le : j ≤ p.R) (wt : m ≤ p.W .inp (j + 1))
    (ht : Fresh (L.Allowed c .inp j d) (p.W .inp (j + 1)) t) (hd : d < j) : L.Tag c j (x.push .inp t d) := by
  have k := hx.content_push len le wt ht (.inr ⟨rfl, hd⟩)
  have e : max j 1 = j := by have := len.two_le; omega
  refine ⟨by rwa [e], k.valid_wt.drop _, ?_⟩
  rw [e, Grid.drop_push]
  exact len.drop

theorem Content.tag_push (hx : L.Content c .inp j x) (le : j ≤ p.R) (wt : p.W .inp j ≤ p.W .inp (j + 1))
    (ht : Fresh (L.Allowed c .inp j d) (p.W .inp (j + 1)) t) (hd : d < j) : L.Tag c j (x.push .inp t d) :=
  hx.valid.tag_push hx.contentLen le wt ht hd

/-- Lemma 24.14(f): two tags of one stage merge to a tag, if their actual term widths leave room. -/
theorem Tag.merge (hx : L.Tag c j x) (hy : L.Tag c j y) (vx : L.Valid c m x) (vy : L.Valid c m' y)
    (fx : L.Fits c ω x) (fy : L.Fits c ω y) (dep : x.SameDep y) (wt : m + m' ≤ p.W .inp (max j 1 + 1)) :
    L.Tag c j (x.merge y) := by
  have k := hx.content.merge hy.content vx vy fx fy dep wt
  refine ⟨k, k.valid_wt.drop _, ?_⟩
  rw [Grid.drop_merge]
  exact hx.cut.cutLen.merge hy.cut.cutLen

/-! ## Output grids -/

/-- Lemma 24.14(g): two full grids merge to an output grid, if their term widths leave room. -/
theorem Valid.output_merge (hx : L.Valid c m x) (hy : L.Valid c m' y) (full : x.Full) (full' : y.Full)
    (fx : L.Fits c ω x) (fy : L.Fits c ω y) (dep : x.SameDep y) (wt : m + m' ≤ p.wt) : L.Output c (x.merge y) :=
  ⟨(hx.merge hy fx fy (full.joins full') dep).mono wt, full.merge full'⟩

end Palette

end Pke.IndependentFactors
