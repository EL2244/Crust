import ThreeXors.Compression.NoiseSpaces.TracksColorsAndGrids
import ThreeXors.ThinTables.RunningTime.ComputingSetSystems
import Foundations.PolyTime.Search.FewConst

/-! # Computing with tracks, grids and atoms

The tracks, grids and atoms of Sections 24.3 and 24.4 are represented as data, and the operations on them are computable
in polynomial time. Over a computable set system, so are the sets of coordinates that they describe (`ptime_gridSet`,
`ptime_atomSet`). Most of the lemmas are rules for the tactic `ptime`. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Unif

/-- A track as an element of a sum type, by which it is represented as data. -/
def Fam.toSum {R : ℕ} : Fam R → Bool ⊕ Bool ⊕ Fin (R + 1) × Bool
  | .inp => .inl false
  | .item => .inl true
  | .gate q => .inr (.inl q)
  | .tree j q => .inr (.inr (j, q))

/-- An atom as an element of a sum type, by which it is represented as data. -/
def Atom.toSum {p : Consts} {Nd : Type} {C : Codes} : Atom p Nd C → Lit Nd C ⊕ Grid p Nd C
  | .lit l => .inl l
  | .grid x => .inr x

instance {R : ℕ} : Coded (Fam R) := .comap Fam.toSum fun x y h => by cases x <;> cases y <;> simp_all [Fam.toSum]

variable {p : Consts} {Nd : Type} {C : Codes} [Coded Nd] [C.IsCoded]

noncomputable instance : Coded (Grid p Nd C) :=
  .comap (fun x => (x.len, x.term, x.dep)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by simp_all
noncomputable instance : Coded (Atom p Nd C) :=
  .comap Atom.toSum fun x y h => by cases x <;> cases y <;> simp_all [Atom.toSum]

end Pke.IndependentFactors

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd X β : α → Type} {C : α → Codes}
  [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Coded (β a)] {p : α → Consts} {c : α → Bool} {i d : α → ℕ}

/-! ## The terms -/
section Term
variable {l : ∀ a, Lit (Nd a) (C a)} {own : ∀ a, Lit (Nd a) (C a) → Prop}

@[ptime] theorem ptime_source (hl : PTime e l) : PTime e fun a => source (l a) := by
  refine .litCases (f := fun _ => source) hl ?_ ?_ ?_ ?_ <;> unfold source <;> ptime
theorem pdec_isNode (hl : PTime e l) : PDec e fun a => ∃ ν, l a = .node ν :=
  (PDec.eq (ptime_source hl) .none).congr fun a => by cases l a <;> simp [source]

/-- It can be decided whether a set of literals is a consistent term of at most `i` nodes and literals of the pool
`own`. -/
@[ptime] theorem pdec_fresh {t : ∀ a, Finset (Lit (Nd a) (C a))}
    (hown : PDec (ext e fun a => Lit (Nd a) (C a)) fun q => own q.1 q.2) (hi : PTime e i) (ht : PTime e t) :
    PDec e fun a => Fresh (own a) (i a) (t a) :=
  PDec.congr (p := fun a => NoClash (t a) ∧ #(t a) ≤ i a ∧ ∀ l ∈ t a, (∃ ν, l = .node ν) ∨ own a l)
    (by ptime [pdec_isNode]) fun _ => ⟨fun t => ⟨t.1, t.2, t.3⟩, fun t => ⟨t.1, t.2.1, t.2.2⟩⟩

/-- If their width is bounded by a constant, then these terms can be listed by trying all small sets of literals. -/
theorem few_fresh [∀ a, Finite (Nd a)] (lits : Listed e fun a => Lit (Nd a) (C a))
    (hown : PDec (ext e fun a => Lit (Nd a) (C a)) fun q => own q.1 q.2) (hi : PTime e i) {k : ℕ} (le : ∀ a, i a ≤ k) :
    UFew e fun a => Fresh (own a) (i a) :=
  ((UFew.univ lits).finsets_const k).of_imp (by ptime) fun a _ t => ⟨t.card_le.trans (le a), fun _ _ => trivial⟩
end Term

/-! ## The tracks -/
section Fam
variable {R : α → ℕ}

@[ptime] theorem ptime_inp : PTime e fun a => (.inp : Fam (R a)) := PTree.const _
@[ptime] theorem ptime_item : PTime e fun a => (.item : Fam (R a)) := PTree.const _
@[ptime] theorem ptime_gate (hc : PTime e c) : PTime e fun a => (.gate (c a) : Fam (R a)) :=
  show PTime e fun a => (Fam.gate (R := R a) (c a)).toSum from hc.inl.inr
@[ptime] theorem ptime_tree {j : ∀ a, Fin (R a + 1)} (hj : PTime e j) (hc : PTime e c) :
    PTime e fun a => Fam.tree (j a) (c a) :=
  show PTime e fun a => (Fam.tree (j a) (c a)).toSum from (hj.pair hc).inr.inr

/-- A function of a track is computed in polynomial time if it is so for each of the four kinds of tracks. -/
theorem _root_.Pke.IndependentFactors.Fam.ptimeCases {h : ∀ a, Fam (R a)} {f : ∀ a, Fam (R a) → β a} (hh : PTime e h)
    (inp : PTime e fun a => f a .inp) (gate : PTime (ext e fun _ => Bool) fun q => f q.1 (.gate q.2))
    (tree : PTime (ext e fun a => Fin (R a + 1) × Bool) fun q => f q.1 (.tree q.2.1 q.2.2))
    (item : PTime e fun a => f a .item) : PTime e fun a => f a (h a) := by
  have code : PTime e fun a => (h a).toSum := hh
  have : PTime e fun a => Sum.elim (fun b => bif b then f a .item else f a .inp)
      (Sum.elim (fun q => f a (.gate q)) fun x => f a (.tree x.1 x.2)) (h a).toSum :=
    code.sumElim (by ptime) <| PTime.var.sumElim gate⟪fun p => ⟨p.1.1, p.2⟩⟫ tree⟪fun p => ⟨p.1.1, p.2⟩⟫
  exact this.congr fun a => by cases h a <;> rfl

/-- The same for deciding a property of a track. -/
theorem pdec_track_cases {h : ∀ a, Fam (R a)} {f : ∀ a, Fam (R a) → Prop} (hh : PTime e h)
    (inp : PDec e fun a => f a .inp) (gate : PDec (ext e fun _ => Bool) fun q => f q.1 (.gate q.2))
    (tree : PDec (ext e fun a => Fin (R a + 1) × Bool) fun q => f q.1 (.tree q.2.1 q.2.2))
    (item : PDec e fun a => f a .item) : PDec e fun a => f a (h a) :=
  open Classical in Fam.ptimeCases (f := fun a h => decide (f a h)) hh inp gate tree item
@[ptime] theorem pdec_above {f h : ∀ a, Fam (R a)} (hf : PTime e f) (hh : PTime e h) :
    PDec e fun a => (f a).Above (h a) := by
  refine pdec_track_cases (f := fun a f => f.Above (h a)) hf (.const False) ?_ ?_ (.const False)
  · refine pdec_track_cases (f := fun q : Σ _, Bool => (Fam.gate q.2).Above) hh.weaken ?_ ?_ ?_ ?_ <;>
      unfold Fam.Above <;> ptime
  · refine pdec_track_cases (f := fun q : Σ a, Fin (R a + 1) × Bool => (Fam.tree q.2.1 q.2.2).Above) hh.weaken
      ?_ ?_ ?_ ?_ <;> unfold Fam.Above <;> ptime
@[ptime] theorem pdec_below {f h : ∀ a, Fam (R a)} (hf : PTime e f) (hh : PTime e h) (hi : PTime e i) :
    PDec e fun a => (f a).Below (h a) (i a) := by
  refine pdec_track_cases (f := fun a f => f.Below (h a) (i a)) hf (.const False) (.const False) ?_ ?_
  · refine pdec_track_cases (f := fun (q : Σ a, Fin (R a + 1) × Bool) h => (Fam.tree q.2.1 q.2.2).Below h (i q.1))
      hh.weaken ?_ ?_ ?_ ?_ <;> unfold Fam.Below <;> ptime
  · refine pdec_track_cases (f := fun a h => Fam.item.Below h (i a)) hh ?_ ?_ ?_ ?_ <;> unfold Fam.Below <;> ptime
@[ptime] theorem pdec_isListIndex (hi : PTime e i) (hd : PTime e d) : PDec e fun a => IsListIndex (i a) (d a) := by
  unfold IsListIndex
  ptime
end Fam

/-! ## The constants -/

/-- The constants of Definition 24.5 do not depend on the input. -/
structure UConsts (e : α → Unif.Tree) (p : α → Consts) : Prop where
  fixed : ∃ p₀, p = fun _ => p₀

namespace UConsts

theorem const (p₀ : Consts) : UConsts e fun _ => p₀ := ⟨p₀, rfl⟩

variable (h : UConsts e p)
include h

theorem pull (φ : α' → α) (_ : PTree e' fun a => e (φ a)) : UConsts e' fun a => p (φ a) := by
  obtain ⟨_, rfl⟩ := h
  exact const _

/-- A value that depends only on the constants is computable. -/
theorem ptime_of_consts {γ : Type} [Coded γ] (f : Consts → γ) : PTime e fun a => f (p a) := by
  obtain ⟨_, rfl⟩ := h
  exact .const _

/-- A number that depends only on the constants is bounded. -/
theorem exists_le (f : Consts → ℕ) : ∃ k, ∀ a, f (p a) ≤ k := by
  obtain ⟨_, rfl⟩ := h
  exact ⟨_, fun _ => le_rfl⟩
@[ptime] theorem R : PTime e fun a => (p a).R := h.ptime_of_consts _
@[ptime] theorem wt : PTime e fun a => (p a).wt := h.ptime_of_consts _
@[ptime] theorem nC : PTime e fun a => (p a).nC := h.ptime_of_consts _
@[ptime] theorem nK : PTime e fun a => (p a).nK := h.ptime_of_consts _
@[ptime] theorem nB : PTime e fun a => (p a).nB := h.ptime_of_consts _
@[ptime] theorem n₀ : PTime e fun a => (p a).n₀ := h.ptime_of_consts _
@[ptime] theorem n₁ : PTime e fun a => (p a).n₁ := h.ptime_of_consts _

/-- The tracks can be listed. -/
@[ptime] theorem fam : Listed e fun a => Fam (p a).R := by
  obtain ⟨_, rfl⟩ := h
  exact .const _

/-- The term widths W(h, i) are looked up in a finite table. -/
theorem W {f : ∀ a, Fam (p a).R} (hf : PTime e f) (hi : PTime e i) (le : ∀ a, i a ≤ (p a).R + 1) :
    PTime e fun a => (p a).W (f a) (i a) := by
  obtain ⟨p, rfl⟩ := h
  exact .app (fun _ (q : Fam p.R × Fin (p.R + 2)) => p.W q.1 q.2) (fun a => (f a, ⟨i a, Nat.lt_succ_of_le (le a)⟩))
    (.const _) (hf.pair hi)
@[ptime] theorem empty : PTime e fun a => (.empty : Grid (p a) (Nd a) (C a)) :=
  show PTime e fun a => (fun _ : Fam (p a).R => 0, fun (_ : Fam (p a).R) (_ : (p a).Ix) =>
    (∅ : Finset (Lit (Nd a) (C a))), fun _ : (p a).Ix => 0) by ptime

end UConsts

/-! ## The grids -/
section Grid
variable {x y : ∀ a, Grid (p a) (Nd a) (C a)} {f : ∀ a, Fam (p a).R} {t : ∀ a, Finset (Lit (Nd a) (C a))}

@[ptime] theorem ptime_gridMk {len : ∀ a, Fam (p a).R → ℕ}
    {term : ∀ a, Fam (p a).R → (p a).Ix → Finset (Lit (Nd a) (C a))} {dep : ∀ a, (p a).Ix → ℕ} (hlen : PTime e len)
    (hterm : PTime e term) (hdep : PTime e dep) : PTime e fun a => Grid.mk (len a) (term a) (dep a) :=
  hlen.pair (hterm.pair hdep)
@[ptime] theorem ptime_len (hx : PTime e x) : PTime e fun a => (x a).len := PTree.fst hx
@[ptime] theorem ptime_term (hx : PTime e x) : PTime e fun a => (x a).term := (PTree.snd hx).fst
@[ptime] theorem ptime_dep (hx : PTime e x) : PTime e fun a => (x a).dep := (PTree.snd hx).snd

variable (hx : PTime e x)
include hx

@[ptime] theorem ptime_merge (hy : PTime e y) : PTime e fun a => (x a).merge (y a) := by
  have := (ptime_len hx).listed
  have := (ptime_dep hx).listed
  unfold Grid.merge
  ptime
@[ptime] theorem ptime_drop (hf : PTime e f) : PTime e fun a => (x a).drop (f a) := by
  have := (ptime_len hx).listed
  have := (ptime_dep hx).listed
  unfold Grid.drop
  ptime
@[ptime] theorem ptime_next (hf : PTime e f) : PTime e fun a => (x a).next (f a) := by
  unfold Grid.next
  ptime
@[ptime] theorem ptime_push (hf : PTime e f) (ht : PTime e t) (hd : PTime e d) :
    PTime e fun a => (x a).push (f a) (t a) (d a) := by
  have := (ptime_len hx).listed
  have := (ptime_dep hx).listed
  unfold Grid.push
  ptime
@[ptime] theorem pdec_full : PDec e fun a => (x a).Full := by
  have := (ptime_len hx).listed
  have := PTime.of_listed_fin (ptime_dep hx).listed
  unfold Grid.Full
  ptime
end Grid

/-! ## The atoms -/
section Atom
variable {y : ∀ a, Atom (p a) (Nd a) (C a)}

@[ptime] theorem ptime_atomLit {l : ∀ a, Lit (Nd a) (C a)} (hl : PTime e l) :
    PTime e fun a => (.lit (l a) : Atom (p a) (Nd a) (C a)) := PTree.node (.const _) hl
@[ptime] theorem ptime_atomGrid {x : ∀ a, Grid (p a) (Nd a) (C a)} (hx : PTime e x) :
    PTime e fun a => Atom.grid (x a) := PTree.node (.const _) hx

/-- A function of an atom is computed in polynomial time if it is so for literals and for grids. -/
theorem _root_.Pke.IndependentFactors.Atom.ptimeCases {f : ∀ a, Atom (p a) (Nd a) (C a) → β a} (hy : PTime e y)
    (lit : PTime (ext e fun a => Lit (Nd a) (C a)) fun q => f q.1 (.lit q.2))
    (grid : PTime (ext e fun a => Grid (p a) (Nd a) (C a)) fun q => f q.1 (.grid q.2)) : PTime e fun a => f a (y a) :=
  (PTime.sumElim (show PTime e fun a => (y a).toSum from hy) lit grid).congr fun a => by cases y a <;> rfl

/-- The same for deciding a property of an atom. -/
theorem pdec_atom_cases {f : ∀ a, Atom (p a) (Nd a) (C a) → Prop} (hy : PTime e y)
    (lit : PDec (ext e fun a => Lit (Nd a) (C a)) fun q => f q.1 (.lit q.2))
    (grid : PDec (ext e fun a => Grid (p a) (Nd a) (C a)) fun q => f q.1 (.grid q.2)) : PDec e fun a => f a (y a) :=
  open Classical in Atom.ptimeCases (f := fun a y => decide (f a y)) hy lit grid
end Atom

/-! ## The sets -/

variable [∀ a, Finite (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]

/-- The intersection of a computed family of sets of coordinates is computable. -/
theorem ptime_inf {s : ∀ a, Finset (β a)} {g : ∀ a, β a → Finset (X a)} (hX : Listed e X) (hs : PTime e s)
    (hg : PTime (ext e β) fun q => g q.1 q.2) : PTime e fun a => (s a).inf (g a) :=
  PTime.congr (f := fun a => univ.filter fun x => ∀ y ∈ s a, x ∈ g a y) (by ptime) fun _ => Finset.ext fun _ => by
    rw [← singleton_subset_iff, Finset.le_inf_iff]
    simp

variable {σ : ∀ a, System (Nd a) (C a) (X a)} (hσ : USystem e σ) {x : ∀ a, Grid (p a) (Nd a) (C a)}
include hσ

/-- The set of the list of one track in a grid is computable. -/
@[ptime] theorem ptime_row {f : ∀ a, Fam (p a).R} (hx : PTime e x) (hf : PTime e f) :
    PTime e fun a => (x a).row (σ a) (f a) := by
  have := hσ.points
  have := (ptime_dep hx).listed
  simp only [Grid.row, sup_eq_biUnion]
  ptime [USystem.meet]
@[ptime] theorem ptime_gridSet (hx : PTime e x) : PTime e fun a => (x a).set (σ a) :=
  ptime_inf hσ.points (.univ (ptime_len hx).listed) (by ptime)
@[ptime] theorem ptime_atomSet {y : ∀ a, Atom (p a) (Nd a) (C a)} (hy : PTime e y) : PTime e fun a => (y a).set (σ a) :=
  Atom.ptimeCases (f := fun a => Atom.set (σ a)) hy hσ.real.unlam (ptime_gridSet (hσ.pull _ ptree_ext) .var)

end Pke.IndependentFactors.Time
