import ThreeXors.ThinTables.Windows.StocksOfLiterals
import Foundations.Math.FixedOrder

/-! # Tracks, colors and grids

The definitions of Sections 24.3 and 24.4. A grid describes the window of a remainder on its way through the passes. It
has a list of terms for each track (`Fam`). A list stands for the union of the sets of its terms, and the grid for the
intersection of its lists. Each pass pushes a term onto one list, and a cross term merges two grids.

A palette colors the codes by sheet, track and pass. Terms pushed in different passes have different colors, apart from
their marks, which is what keeps them from conflicting. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Finset Pke.Keys

/-- The source of a literal: a region code, a bipartition or a partition. -/
abbrev Src (C : Codes) : Type := C.Region ⊕ C.Plain ⊕ C.Part

/-- The tracks (Definition 24.3). Unknown terms use `inp` (the paper's In) at the hidden bits, `gate p` (Ga) on the
lower levels of the circuit and `tree j p` (Tr) on its upper levels. Here `p` is the parity of the level, and `j` is the
pass in which the circuit's value is planted. The track `item` (Path) describes the windows of wires. -/
inductive Fam (R : ℕ) : Type
  | inp
  | gate (p : Bool)
  | tree (j : Fin (R + 1)) (p : Bool)
  | item
  deriving DecidableEq

instance (R : ℕ) : Fintype (Fam R) :=
  .ofSurjective (α := Option (Option (Option (Fin (R + 1)) × Bool)))
    (fun | none => .inp | some none => .item | some (some (none, p)) => .gate p | some (some (some j, p)) => .tree j p)
    (fun | .inp => ⟨none, rfl⟩ | .item => ⟨some none, rfl⟩ | .gate p => ⟨some (some (none, p)), rfl⟩
         | .tree j p => ⟨some (some (some j, p)), rfl⟩)

/-- The first track is above the second: its noise products give rise to unknown terms in the second. -/
def Fam.Above {R : ℕ} : Fam R → Fam R → Prop
  | .gate _, .inp => True
  | .gate p, .gate p' => p ≠ p'
  | .tree _ _, .gate _ => True
  | .tree j p, .tree j' p' => j = j' ∧ p ≠ p'
  | _, _ => False

/-- The track `f` is below `h` at `i`: a finished list of `f` may occur in a window of `h` in pass `i`. This is not the
converse of `Fam.Above`. -/
def Fam.Below {R : ℕ} : (f h : Fam R) → (i : ℕ) → Prop
  | .item, .gate _, _ => True
  | .tree j _, .inp, i => max j.1 1 < i
  | _, _, _ => False

/-- The number of passes and the bounds on the widths of terms (Definitions 24.3 and 24.5). -/
structure Consts : Type where
  /-- The number of the last pass. -/
  R : ℕ
  /-- The term width of the contents of each track and pass. -/
  W : Fam R → ℕ → ℕ
  /-- A common bound on the term widths of all grids. -/
  wt : ℕ
  /-- The width of a short term, such as one inside two halves. -/
  nS : ℕ
  /-- The width of a core. -/
  nC : ℕ
  /-- The number of kinds of noise products. -/
  nK : ℕ
  /-- The number of literals in a base term. -/
  nB : ℕ
  le_R : 33 ≤ R
  W_le : ∀ f i, i ≤ R + 1 → W f i ≤ wt
  le_nS : 2 * nC + 2 ≤ nS
  le_nB : 18 ≤ nB

namespace Consts
variable (p : Consts)

/-- The indices 0, …, R of the terms in a list. -/
abbrev Ix : Type := Fin (p.R + 1)

/-- The width of the term that lies inside a sheet-feasible set: a term from each list of 16 grids, and one short
term. -/
def n₀ : ℕ := 16 * Fintype.card (Fam p.R) * p.wt + p.nS

/-- The bound on the atoms of a sheet-feasible set: 16 grids and the literals of one short term. -/
def n₁ : ℕ := p.nS + 16

end Consts

/-- The paper's q ∈ I(i): a list of pass `i` has a term at the index `q`. In pass 2 this is only the first term, of
index 1. The next pass removes it, and from then on the indices are 2, …, i - 1. -/
def IsListIndex (i q : ℕ) : Prop := i = 2 ∧ q = 1 ∨ 2 ≤ q ∧ q < i

instance : DecidableRel IsListIndex := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- A grid (Definition 24.7): a list of terms for each track, with the pass that the list has reached. -/
@[ext] structure Grid (p : Consts) (Nd : Type) (C : Codes) : Type where
  /-- The pass of the list of each track, or 0 if the list is absent. -/
  len : Fam p.R → ℕ
  /-- The term for each track and index. -/
  term : Fam p.R → p.Ix → Finset (Lit Nd C)
  /-- The grade of each term in the list of the inputs: the earlier pass whose marks it may contain. -/
  dep : p.Ix → ℕ

variable {p : Consts} {Nd : Type} {C : Codes}

namespace Grid

noncomputable instance : DecidableEq (Grid p Nd C) := Classical.decEq _

/-- The empty grid, in which every list is absent. Its set is everything. -/
def empty : Grid p Nd C := ⟨0, fun _ _ => ∅, 0⟩

/-- The merge x ⊔ y (Definition 24.8), which unites the terms of two grids one by one. It describes the window of a
cross term. -/
noncomputable def merge (x y : Grid p Nd C) : Grid p Nd C :=
  ⟨fun f => max (x.len f) (y.len f), fun f q => x.term f q ∪ y.term f q, fun q => max (x.dep q) (y.dep q)⟩

/-- The grid x ∖ h, without the list of the track `h`. -/
def drop (x : Grid p Nd C) (h : Fam p.R) : Grid p Nd C :=
  ⟨fun f => if f = h then 0 else x.len f, fun f q => if f = h then ∅ else x.term f q,
    fun q => if h = .inp then 0 else x.dep q⟩

/-- The index nx(x, h) at which the list of `h` receives its next term. -/
def next (x : Grid p Nd C) (h : Fam p.R) : ℕ := max (x.len h) 1

/-- The effect of one pass (Definition 24.8): the term `t`, of grade `d`, is appended to the list of `h`, and an older
term of index 1 is removed. -/
def push (x : Grid p Nd C) (h : Fam p.R) (t : Finset (Lit Nd C)) (d : ℕ) : Grid p Nd C :=
  ⟨fun f => if f = h then x.next h + 1 else x.len f,
    fun f q => if f = h ∧ q.1 = x.next h then t else if f = h ∧ q.1 = 1 then ∅ else x.term f q,
    fun q => if h = .inp ∧ q.1 = x.next h then d else x.dep q⟩

/-- The grids are aligned: where both have a list, the two lists have the same pass. -/
def Joins (x y : Grid p Nd C) : Prop := ∀ f, x.len f = y.len f ∨ x.len f = 0 ∨ y.len f = 0

/-- The grids agree in grades: their grades are equal, or one of them has no list of the track of the inputs. -/
def SameDep (x y : Grid p Nd C) : Prop := x.dep = y.dep ∨ x.len .inp = 0 ∨ y.len .inp = 0

/-- Every list is absent or has completed all its passes. -/
def Full (x : Grid p Nd C) : Prop := ∀ f, x.len f = 0 ∨ x.len f = p.R + 1

/-- The grid uses the color `(f, q)`: literals of this color may occur in its terms. -/
def Uses (x : Grid p Nd C) (f : Fam p.R) (q : ℕ) : Prop := q < x.len f ∨ ∃ g, x.len g = 2 ∧ f.Above g

variable {X : Type} [Fintype X] [DecidableEq X] (σ : System Nd C X)

/-- The set of one list: the union of the sets of its terms, or everything if the list is absent. -/
noncomputable def row (x : Grid p Nd C) (f : Fam p.R) : Finset X :=
  if x.len f = 0 then univ else ({q : p.Ix | IsListIndex (x.len f) q} : Finset _).sup fun q => σ.meet (x.term f q)

/-- The set of a grid: the intersection of the sets of its lists. -/
noncomputable def set (x : Grid p Nd C) : Finset X := univ.inf (x.row σ)

end Grid

/-- A palette (Definition 24.6): the colors of the sources on both sheets, the marks, the codes of the noise products,
and the reference labels. -/
structure Palette (p : Consts) (Nd : Type) (C : Codes) : Type where
  /-- The color of a source, if it has one: a sheet, a track and a pass. -/
  col : Src C → Option (Bool × Fam p.R × ℕ)
  /-- The marks, which may be carried into the terms of later passes. No two of them conflict. -/
  mark : Lit Nd C → Prop
  mark_not_clash : ∀ l l', mark l → mark l' → ¬l.Clash l'
  /-- The region code of the noise products of each sheet, track and pass. -/
  pl : Bool → Fam p.R → ℕ → C.Region
  col_pl : ∀ c h i, i ≤ p.R → col (.inl (pl c h i)) = some (c, h, max i 1)
  /-- For each sheet, track, pass and kind, the part that the cores on both sides of a noise product may contain. -/
  cell : Bool → Fam p.R → ℕ → ℕ → C.Part × C.Cell
  col_cell : ∀ c h i k, i ≤ p.R → col (.inr (.inr (cell c h i k).1)) = some (c, h, max i 1)
  /-- The number of reference labels. -/
  nI : ℕ
  /-- The reference labels. -/
  ids : Fin nI → C.Label

namespace Palette

variable (L : Palette p Nd C) (c : Bool)

/-- The color of a literal, which is that of its source: a sheet, a track and a pass. -/
def litColor (l : Lit Nd C) : Option (Bool × Fam p.R × ℕ) := (source l).bind L.col

/-- The source has a color of the sheet `c`. -/
def Chain (v : Src C) : Prop := ∃ f q, L.col v = some (c, f, q)

/-- The pool Col of the literals with a color of the sheet `c`. -/
def Colored (l : Lit Nd C) : Prop := ∃ f q, L.litColor l = some (c, f, q)

/-- The pool Al(f, q, d) for the term of track `f`, index `q` and grade `d`. The three cases are the paper's
(Own color), (Upper color) and (Mark). -/
def Allowed (f : Fam p.R) (q d : ℕ) (l : Lit Nd C) : Prop :=
  L.litColor l = some (c, f, q) ∨ (q = 1 ∧ ∃ f' q', f'.Above f ∧ L.litColor l = some (c, f', q')) ∨
    2 ≤ q ∧ f = .inp ∧ L.mark l ∧ L.litColor l = some (c, .inp, d)

/-- The grid has term width `m` on the sheet `c` (Definition 24.7): its lists are well formed, and each of its terms has
at most `m` literals, which are nodes or come from the term's pool. -/
structure Valid (m : ℕ) (x : Grid p Nd C) : Prop where
  /-- With the next field, the paper's (Pass range). -/
  len_le : ∀ f, x.len f ≤ p.R + 1
  len_ne : ∀ f, x.len f ≠ 1
  /-- (Support). -/
  off : ∀ f (q : p.Ix), ¬IsListIndex (x.len f) q → x.term f q = ∅
  /-- (Pool terms). -/
  fresh : ∀ f (q : p.Ix), Fresh (L.Allowed c f q (x.dep q)) m (x.term f q)
  /-- (Grade): the marks in a term come from an earlier pass. -/
  dep_lt : ∀ q : p.Ix, x.dep q = 0 ∨ IsListIndex (x.len .inp) q ∧ x.dep q < q

open Classical in
/-- The part of the term of track `f` and index `q` that a fitting label must satisfy: all of it if `q = 1`, and
otherwise the literals of its own color. -/
noncomputable def posOf (f : Fam p.R) (q : ℕ) (t : Finset (Lit Nd C)) : Finset (Lit Nd C) :=
  {l ∈ t | q = 1 ∨ L.litColor l = some (c, f, q)}

/-- The paper's pos(x): the literals of a grid that a fitting label must satisfy. Marks of earlier passes are left
out. -/
noncomputable def pos (x : Grid p Nd C) : Finset (Lit Nd C) :=
  univ.biUnion fun a : Fam p.R × p.Ix => L.posOf c a.1 a.2 (x.term a.1 a.2)

/-- The grid fits the label `ω`. During the passes, this is what makes grids overlap. -/
def Fits (ω : C.Label) (x : Grid p Nd C) : Prop := ∀ l ∈ L.pos c x, l.Holds ω

/-- The literal has a color of the sheet `c` that the grid does not use. -/
def Unused (x : Grid p Nd C) (l : Lit Nd C) : Prop := ∃ f q, L.litColor l = some (c, f, q) ∧ ¬x.Uses f q

/-- A content of the track `h` of pass `i` (Definition 24.9): a list of `h` that has reached pass `i ≥ 2`, together with
finished lists of tracks below `h`. It is final if `i = R + 1`. -/
structure Content (h : Fam p.R) (i : ℕ) (x : Grid p Nd C) : Prop where
  valid : L.Valid c (p.W h i) x
  two_le : 2 ≤ i
  len : x.len h = i
  cut : ∀ f, f ≠ h → x.len f = 0 ∨ x.len f = p.R + 1 ∧ f.Below h i

/-- A filter of the track `h` at `i`, of term width `m` (Definition 24.9): a grid that consists of finished lists of
tracks below `h`. -/
structure Cut (h : Fam p.R) (i m : ℕ) (x : Grid p Nd C) : Prop where
  valid : L.Valid c m x
  cut : ∀ f, x.len f = 0 ∨ x.len f = p.R + 1 ∧ f.Below h i

/-- A tag of stage `j` (Definition 24.9). It describes the window of a table that is planted at the inputs in
pass `j`. -/
structure Tag (j : ℕ) (x : Grid p Nd C) : Prop where
  content : L.Content c .inp (max j 1 + 1) x
  cut : L.Cut c .inp (max j 1) p.wt (x.drop .inp)

/-- The tags of the track `h`, by which its main cofactors may be cut: its filters at 0 and, for a track of trees, the
tags of its stage. -/
def TagOf (h : Fam p.R) (x : Grid p Nd C) : Prop := L.Cut c h 0 p.wt x ∨ ∃ j q, h = .tree j q ∧ L.Tag c j x

/-- An output grid (Definition 24.9): all its lists are finished. These grids give the windows of the space S. -/
structure Output (x : Grid p Nd C) : Prop where
  valid : L.Valid c p.wt x
  full : x.Full

/-- The reference labels are `M`-universal: every consistent term of at most `M` literals is satisfied by one of
them. -/
def LabelsUniversal (M : ℕ) : Prop := ∀ t : Finset (Lit Nd C), NoClash t → #t ≤ M → ∃ i, ∀ l ∈ t, l.Holds (L.ids i)

end Palette

/-- An atom (Definition 24.18) is a literal or a grid. A set of atoms stands for the intersection of their sets. -/
inductive Atom (p : Consts) (Nd : Type) (C : Codes) : Type
  | lit (l : Lit Nd C)
  | grid (x : Grid p Nd C)

namespace Atom

noncomputable instance : DecidableEq (Atom p Nd C) := Classical.decEq _

theorem lit_injective : Function.Injective (lit : Lit Nd C → Atom p Nd C) := fun _ _ => lit.inj

theorem grid_injective : Function.Injective (grid : Grid p Nd C → Atom p Nd C) := fun _ _ => grid.inj

/-- A term viewed as a set of atoms, one per literal. -/
def ofTerm (t : Finset (Lit Nd C)) : Finset (Atom p Nd C) := t.map ⟨lit, lit_injective⟩

variable {X : Type} [Fintype X] [DecidableEq X] (σ : System Nd C X)

/-- The set of an atom. -/
noncomputable def set : Atom p Nd C → Finset X
  | lit l => σ.real l
  | grid x => x.set σ

end Atom

namespace Palette

variable (L : Palette p Nd C) (c : Bool) {X : Type} [Fintype X] [DecidableEq X] (σ : System Nd C X)

/-- The atoms of the sheet `c`: nodes, literals with a color of this sheet, and its grids of term width `wt`. -/
def IsAtom : Atom p Nd C → Prop
  | .lit l => (∃ ν, l = .node ν) ∨ L.Colored c l
  | .grid x => L.Valid c p.wt x

/-- A sheet-feasible set (Definition 24.18): a few atoms of the sheet `c`, whose intersection contains the set of a
consistent term of bounded width. -/
structure Realizable (θ : Finset (Atom p Nd C)) : Prop where
  card : #θ ≤ p.n₁
  mem : ∀ a ∈ θ, L.IsAtom c a
  term : ∃ t, Fresh (L.Colored c) p.n₀ t ∧ σ.meet t ⊆ θ.inf (Atom.set σ)

end Palette

end Pke.IndependentFactors
