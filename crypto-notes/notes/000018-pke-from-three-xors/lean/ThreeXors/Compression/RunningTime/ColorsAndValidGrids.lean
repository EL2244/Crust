import ThreeXors.Compression.NoiseSpaces.ValidGrids
import ThreeXors.Compression.RunningTime.GridsAndAtoms

/-! # Listing grids and sheet-feasible sets

Part of Proposition 29.9(b), for the objects of Sections 24.3 and 24.4. Over a computable palette, the filters,
contents, tags and output grids can be recognized in polynomial time. A grid of constant term width consists of a
constant number of literals and small numbers, so these grids can be listed (`few_grids_of_width`), and so can the
sheet-feasible sets (`few_sheetFeasible`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd X : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded]
  [∀ a, Coded (Nd a)] [∀ a, Finite (Nd a)] {p : α → Consts}

/-- The palette `L a` (Definition 24.6) is computed from the input `e a` in polynomial time, the literals are listed,
and the constants do not depend on the input. -/
structure UPalette (e : α → Unif.Tree) (L : ∀ a, Palette (p a) (Nd a) (C a)) : Prop where
  consts : UConsts e p
  lits : Listed e fun a => Lit (Nd a) (C a)
  /-- The colors of the sources. -/
  col : PTime e fun a => (L a).col
  mark : PDec (ext e fun a => Lit (Nd a) (C a)) fun q => (L q.1).mark q.2
  /-- The region codes of the noise products. -/
  pl : PTime (ext e fun a => Bool × Fam (p a).R × ℕ) fun q => (L q.1).pl q.2.1 q.2.2.1 q.2.2.2
  /-- Their cells. -/
  cell : PTime (ext e fun a => Bool × Fam (p a).R × ℕ × ℕ) fun q => (L q.1).cell q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  /-- The reference labels. -/
  ids : PTime e fun a => (L a).ids

namespace UPalette

variable {L : ∀ a, Palette (p a) (Nd a) (C a)} (h : UPalette e L) {c : α → Bool} {i d m : α → ℕ}
  {f : ∀ a, Fam (p a).R} {l : ∀ a, Lit (Nd a) (C a)} {x : ∀ a, Grid (p a) (Nd a) (C a)}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UPalette e' fun a => L (φ a) :=
  ⟨h.consts.pull φ hφ, h.lits.pull φ hφ, h.col.pull φ hφ, h.mark.pull _ (hφ.ext_map _), h.pl.pull _ (hφ.ext_map _),
    h.cell.pull _ (hφ.ext_map _), h.ids.pull φ hφ⟩
theorem weaken {ι : α → Type} [∀ a, Coded (ι a)] : UPalette (ext e ι) fun q => L q.1 := h.pull _ ptree_ext

attribute [ptime] col ids

/-- The number of reference labels is computable. -/
@[ptime] theorem nI : PTime e fun a => (L a).nI := .of_listed_fin h.ids.listed
@[ptime] theorem pdec_isMark (hl : PTime e l) : PDec e fun a => (L a).mark (l a) :=
  h.mark.pull (fun a => ⟨a, l a⟩) hl.ptree_ext
@[ptime] theorem ptime_paletteCode (hc : PTime e c) (hf : PTime e f) (hi : PTime e i) :
    PTime e fun a => (L a).pl (c a) (f a) (i a) :=
  h.pl.pull (fun a => ⟨a, c a, f a, i a⟩) (hc.pair (hf.pair hi)).ptree_ext
@[ptime] theorem ptime_paletteCell (hc : PTime e c) (hf : PTime e f) (hi : PTime e i) (hd : PTime e d) :
    PTime e fun a => (L a).cell (c a) (f a) (i a) (d a) :=
  h.cell.pull (fun a => ⟨a, c a, f a, i a, d a⟩) (hc.pair (hf.pair (hi.pair hd))).ptree_ext

/-! ## Literals -/

@[ptime] theorem ptime_litColor (hl : PTime e l) : PTime e fun a => (L a).litColor (l a) := by
  unfold Palette.litColor
  ptime

/-- It can be decided whether a source has a color of the sheet `c`. -/
@[ptime] theorem chain {v : ∀ a, Src (C a)} (hc : PTime e c) (hv : PTime e v) :
    PDec e fun a => (L a).Chain (c a) (v a) :=
  PDec.congr (p := fun a => ((L a).col (v a)).map Prod.fst = some (c a)) (by ptime) fun _ => by simp [Palette.Chain]
@[ptime] theorem pdec_colored (hc : PTime e c) (hl : PTime e l) : PDec e fun a => (L a).Colored (c a) (l a) :=
  PDec.congr (p := fun a => ((L a).litColor (l a)).map Prod.fst = some (c a)) (by ptime) fun _ => by
    simp [Palette.Colored]

/-- It can be decided whether a literal has a color of the sheet `c` with the property `P`. -/
theorem pdec_exists_color {P : ∀ a, Fam (p a).R → ℕ → Prop} (hc : PTime e c) (hl : PTime e l)
    (hP : PDec (ext e fun a => Bool × Fam (p a).R × ℕ) fun q => P q.1 q.2.2.1 q.2.2.2) :
    PDec e fun a => ∃ f q, (L a).litColor (l a) = some (c a, f, q) ∧ P a f q :=
  ((UFew.ofOption (h.ptime_litColor hl)).bex (Q := fun a y => y.1 = c a ∧ P a y.2.1 y.2.2) (by ptime)).congr fun a => by
    cases c a <;> simp

/-- Membership in the pool of the literals allowed in a term of a grid can be decided. -/
@[ptime] theorem allowed (hc : PTime e c) (hf : PTime e f) (hi : PTime e i) (hd : PTime e d) (hl : PTime e l) :
    PDec e fun a => (L a).Allowed (c a) (f a) (i a) (d a) (l a) := by
  have := (h.pdec_exists_color (P := fun a g _ => g.Above (f a)) hc hl (by ptime)).congr
    (q := fun a => ∃ g q, g.Above (f a) ∧ (L a).litColor (l a) = some (c a, g, q)) fun _ => by simp only [and_comm]
  unfold Palette.Allowed
  ptime
/-! ## The grids -/

/-- It can be decided whether a grid has term width `m`. -/
@[ptime] theorem valid (hc : PTime e c) (hm : PTime e m) (hx : PTime e x) :
    PDec e fun a => (L a).Valid (c a) (m a) (x a) :=
  have := h.consts
  PDec.congr (p := fun a => (∀ f, (x a).len f ≤ (p a).R + 1) ∧ (∀ f, (x a).len f ≠ 1) ∧
    (∀ f (q : (p a).Ix), ¬IsListIndex ((x a).len f) q → (x a).term f q = ∅) ∧
    (∀ f (q : (p a).Ix), Fresh ((L a).Allowed (c a) f q ((x a).dep q)) (m a) ((x a).term f q)) ∧
    ∀ q : (p a).Ix, (x a).dep q = 0 ∨ IsListIndex ((x a).len .inp) q ∧ (x a).dep q < q) (by ptime)
    fun _ => ⟨fun v => ⟨v.1, v.2, v.3, v.4, v.5⟩, fun v => ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2⟩⟩
@[ptime] theorem posOf {t : ∀ a, Finset (Lit (Nd a) (C a))} (hc : PTime e c) (hf : PTime e f) (hi : PTime e i)
    (ht : PTime e t) : PTime e fun a => (L a).posOf (c a) (f a) (i a) (t a) := by
  unfold Palette.posOf
  ptime

/-- The term pos(x) of a grid is computable. -/
@[ptime] theorem pos (hc : PTime e c) (hx : PTime e x) : PTime e fun a => (L a).pos (c a) (x a) := by
  have := h.consts
  unfold Palette.pos
  ptime

/-- It can be decided whether a grid fits a label. -/
@[ptime] theorem fits {ω : ∀ a, (C a).Label} (hc : PTime e c) (hω : PTime e ω) (hx : PTime e x) :
    PDec e fun a => (L a).Fits (c a) (ω a) (x a) := by
  unfold Palette.Fits
  ptime

/-- The filters can be recognized. -/
@[ptime] theorem cut (hc : PTime e c) (hf : PTime e f) (hi : PTime e i) (hm : PTime e m) (hx : PTime e x) :
    PDec e fun a => (L a).Cut (c a) (f a) (i a) (m a) (x a) :=
  have := h.consts
  PDec.congr (p := fun a => (L a).Valid (c a) (m a) (x a) ∧
    ∀ g, (x a).len g = 0 ∨ (x a).len g = (p a).R + 1 ∧ g.Below (f a) (i a)) (by ptime)
    fun _ => ⟨fun v => ⟨v.1, v.2⟩, fun v => ⟨v.1, v.2⟩⟩

/-- The contents can be recognized. -/
@[ptime] theorem content (hc : PTime e c) (hf : PTime e f) (hi : PTime e i) (hx : PTime e x) :
    PDec e fun a => (L a).Content (c a) (f a) (i a) (x a) :=
  have := h.consts
  have := h.consts.W hf (hi.minNat h.consts.R.succ) fun _ => min_le_right ..
  PDec.congr (p := fun a => i a ≤ (p a).R + 1 ∧ (L a).Valid (c a) ((p a).W (f a) (min (i a) ((p a).R + 1))) (x a) ∧
    2 ≤ i a ∧ (x a).len (f a) = i a ∧
    ∀ g, g ≠ f a → (x a).len g = 0 ∨ (x a).len g = (p a).R + 1 ∧ g.Below (f a) (i a)) (by ptime)
    fun _ => ⟨fun v => ⟨v.le, (min_eq_left v.le).symm ▸ v.1, v.2, v.3, v.4⟩,
      fun v => ⟨min_eq_left v.1 ▸ v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2⟩⟩

/-- The tags of a stage can be recognized. -/
@[ptime] theorem tag (hc : PTime e c) (hi : PTime e i) (hx : PTime e x) :
    PDec e fun a => (L a).Tag (c a) (i a) (x a) :=
  have := h.consts
  PDec.congr (p := fun a => (L a).Content (c a) .inp (max (i a) 1 + 1) (x a) ∧
    (L a).Cut (c a) .inp (max (i a) 1) (p a).wt ((x a).drop .inp)) (by ptime)
    fun _ => ⟨fun v => ⟨v.1, v.2⟩, fun v => ⟨v.1, v.2⟩⟩

/-- The tags of a track can be recognized. -/
@[ptime] theorem tagOf (hc : PTime e c) (hf : PTime e f) (hx : PTime e x) :
    PDec e fun a => (L a).TagOf (c a) (f a) (x a) := by
  have := h.consts
  unfold Palette.TagOf
  ptime

/-- The output grids can be recognized. -/
@[ptime] theorem output (hc : PTime e c) (hx : PTime e x) : PDec e fun a => (L a).Output (c a) (x a) :=
  have := h.consts
  PDec.congr (p := fun a => (L a).Valid (c a) (p a).wt (x a) ∧ (x a).Full) (by ptime)
    fun _ => ⟨fun v => ⟨v.1, v.2⟩, fun v => ⟨v.1, v.2⟩⟩

/-- The grids of a term width that is at most a constant can be listed, by trying all passes, terms and grades. -/
theorem few_grids_of_width (hc : PTime e c) (hm : PTime e m) {k : ℕ} (le : ∀ a, m a ≤ k) :
    UFew e fun a => (L a).Valid (c a) (m a) := by
  obtain ⟨p, rfl⟩ := h.consts
  have num := UFew.le (e := e) (.const (p.R + 1))
  refine ((UFew.piConst fun _ : Fam p.R => num).prod ((UFew.piConst fun _ : Fam p.R => .piConst fun _ : p.Ix =>
    (UFew.univ h.lits).finsets_const k).prod (.piConst fun _ : p.Ix => num))).of_range
      (f := fun _ y => ⟨y.1, y.2.1, y.2.2⟩) (by ptime) (by ptime) fun a x v =>
    ⟨(x.len, x.term, x.dep), ⟨v.len_le, fun f q => ⟨(v.fresh f q).card_le.trans (le a), fun _ _ => trivial⟩,
      fun q => ?_⟩, rfl⟩
  have := v.dep_lt q
  have := q.2
  dsimp only at *
  omega

/-- The grids of term width wt can be listed. -/
theorem few_grids (hc : PTime e c) : UFew e fun a => (L a).Valid (c a) (p a).wt :=
  let ⟨_, le⟩ := h.consts.exists_le (·.wt)
  h.few_grids_of_width hc h.consts.wt le

/-- The tags of a track can be listed. -/
theorem few_trackTags (hc : PTime e c) (hf : PTime e f) : UFew e fun a => (L a).TagOf (c a) (f a) :=
  (h.few_grids hc).of_imp (by ptime) fun _ _ v => v.valid

/-- The output grids can be listed. -/
theorem few_output (hc : PTime e c) : UFew e fun a => (L a).Output (c a) :=
  (h.few_grids hc).of_imp (by ptime) fun _ _ v => v.valid

/-! ## The atoms -/

@[ptime] theorem isAtom {y : ∀ a, Atom (p a) (Nd a) (C a)} (hc : PTime e c) (hy : PTime e y) :
    PDec e fun a => (L a).IsAtom (c a) (y a) := by
  have := h.consts
  refine pdec_atom_cases (f := fun a => (L a).IsAtom (c a)) hy ?_ ?_ <;> unfold Palette.IsAtom <;> ptime [pdec_isNode]

/-- The atoms of a sheet can be listed. -/
theorem few_atoms (hc : PTime e c) : UFew e fun a => (L a).IsAtom (c a) := by
  refine ((UFew.univ h.lits).sum (h.few_grids hc)).of_range (f := fun _ => Sum.elim .lit .grid) (by ptime) (by ptime) ?_
  rintro a (l | x) v
  exacts [⟨.inl l, trivial, rfl⟩, ⟨.inr x, v, rfl⟩]

variable [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] {σ : ∀ a, System (Nd a) (C a) (X a)}
  (hσ : USystem e σ) (hc : PTime e c)
include hσ hc

/-- The sheet-feasible sets can be recognized, by searching the terms of at most n₀ literals for one whose set is
contained in theirs. -/
@[ptime] theorem realizable {θ : ∀ a, Finset (Atom (p a) (Nd a) (C a))} (hθ : PTime e θ) :
    PDec e fun a => (L a).Realizable (c a) (σ a) (θ a) := by
  have := h.consts
  obtain ⟨_, le⟩ := h.consts.exists_le (·.n₀)
  have := ptime_inf (g := fun a => Atom.set (σ a)) hσ.points hθ (by ptime)
  have term := (few_fresh (own := fun a => (L a).Colored (c a)) h.lits (by ptime) h.consts.n₀ le).bex
    (Q := fun a t => (σ a).meet t ⊆ (θ a).inf (Atom.set (σ a))) (by ptime [USystem.meet])
  exact PDec.congr (p := fun a => #(θ a) ≤ (p a).n₁ ∧ (∀ y ∈ θ a, (L a).IsAtom (c a) y) ∧ _)
    (.and (by ptime) (.and (by ptime) term)) fun _ => ⟨fun v => ⟨v.1, v.2, v.3⟩, fun v => ⟨v.1, v.2.1, v.2.2⟩⟩

/-- The sheet-feasible sets can be listed, since each has at most n₁ atoms. -/
theorem few_sheetFeasible : UFew e fun a => (L a).Realizable (c a) (σ a) :=
  let ⟨k, le⟩ := h.consts.exists_le (·.n₁)
  ((h.few_atoms hc).finsets_const k).of_imp (by ptime) fun a _ v => ⟨v.card.trans (le a), v.mem⟩

end UPalette

end Pke.IndependentFactors.Time
