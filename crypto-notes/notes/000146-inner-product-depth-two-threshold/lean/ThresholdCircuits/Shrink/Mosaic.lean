import ThresholdCircuits.Shrink.Defs
import ThresholdCircuits.Regions.Tiles

/-!
# Mosaics

A mosaic is a sum of networks on one graph. A term chooses a branch, and places on each vertex a tile, which consists of
a label and of strings on the edges. The entry of a tile is a formula, whose degree the label tells. We count the term
if the strings match and the labels satisfy a few linear inequalities.

Dividing a tiling into regions, and shrinking each region, gives a mosaic whose terms have a small total degree
(`Shrink/Regions`). We use this twice: to shrink formulas (`Shrink/Collect`), and to write a program that is too fast
(`Simulation`).
-/

noncomputable section

namespace ThresholdCircuits

open Finset Magnitude

/-- How the vertices `V` read an input `ω : Ω`. In each branch, a vertex has a view of the input, and a kind, which says
how that view is stored in cells. Vertices of the same kind use the same formulas. -/
structure Layout (Ω Branch V : Type) where
  (Kind View : Type)
  Cell : Kind → Type
  [kindFintype : Fintype Kind] [cellFintype : ∀ k, Fintype (Cell k)]
  kind : Branch → V → Kind
  view : Branch → V → Ω → View
  cells : ∀ k, View → Cell k → ℕ

attribute [instance] Layout.kindFintype Layout.cellFintype

variable {Ω Branch V G Check : Type} {N B : ℕ}

/-- A mosaic on the graph with the edges `(v, act g v)`. Its strings have at most `B` tokens of `N` bits. -/
structure Mosaic (Λ : Layout Ω Branch V) (act : G → V → V) (Check : Type) (N B : ℕ) where
  Label : Type
  [labelFintype : Fintype Label]
  entry : Λ.Kind → Label → Λ.View → (G × Bool → List (Bits N)) → ℤ
  counters : Label → Counters
  check : Label → Check → ℤ
  least : Branch → Check → ℤ
  (length degree : Label → ℕ)
  length_le : ∀ l, length l ≤ B
  short : ∀ k l x s, entry k l x s ≠ 0 → ∀ e, (s e).length ≤ length l

namespace Mosaic

attribute [instance] labelFintype

variable [Fintype V] [Fintype Check] {Λ : Layout Ω Branch V} {act : G → V → V} (M : Mosaic Λ act Check N B)

/-- A branch, and a tile for each vertex. -/
abbrev Term : Type := Branch × (V → Tile M.Label G (Bits N) B)

/-- The labels satisfy the linear inequalities of the branch. -/
abbrev Valid (b : Branch) (d : V → M.Label) : Prop := ∀ k, M.least b k ≤ ∑ v, M.check (d v) k

/-- The entry of the tile with the label `l` at the vertex `v`, on the input `ω`. -/
def tile (b : Branch) (ω : Ω) (v : V) (l : M.Label) : (G × Bool → List (Bits N)) → ℤ :=
  M.entry (Λ.kind b v) l (Λ.view b v ω)

/-- The value of a term on the input `ω`. -/
def value (ω : Ω) (t : M.Term) : ℤ := if M.Valid t.1 fun v => (t.2 v).1 then tileValue act (M.tile t.1 ω) t.2 else 0

variable [Fintype Branch] [DecidableEq V] [Fintype G] [DecidableEq G]

/-- In the rounds `R`, the function `f` expands into the terms of the mosaic. Its formulas have magnitude `size`, and
its labels have magnitude `count`. A tile has degree at most `worst`, and a whole term has degree at most `target`, up
to its excess. -/
structure Represents (code : Code (Bits N)) (R : Rounds) (f : Ω → ℤ) (count size worst : ℕ) (target : ℝ) : Prop where
  expands : ∀ ω, Expands R.count (f ω) (fun t : M.Term => ∑ v, M.counters (t.2 v).1) (M.value ω) 1
  cheap : ∀ k l, CheapOnStrings code (Λ.cells k) (mag size) (M.degree l) (M.entry k l)
  /-- The degree of a tile also pays for the cells of its strings. -/
  strings_le : ∀ l, (M.length l + 1) * code.length ≤ M.degree l
  degree_le : ∀ l, M.degree l ≤ worst
  total_le : ∀ ω t, M.value ω t ≠ 0 → (∑ v, M.degree (t.2 v).1 : ℕ) ≤ target + R.excess (∑ v, M.counters (t.2 v).1)
  card_label : Fintype.card M.Label ≤ mag count
  counters_le : ∀ l, (M.counters l).Bounded (mag count)
  check_le : ∀ l k, |M.check l k| ≤ mag count

theorem Represents.mono {M : Mosaic Λ act Check N B} {code : Code (Bits N)} {R : Rounds} {f : Ω → ℤ}
    {a a' s s' W W' : ℕ} {m m' : ℝ} (h : M.Represents code R f a s W m) (ha : a ≤ a') (hs : s ≤ s') (hW : W ≤ W')
    (hm : m ≤ m') : M.Represents code R f a' s' W' m' where
  expands := h.expands
  cheap k l := (h.cheap k l).mono (le_mag le_rfl hs) le_rfl
  strings_le := h.strings_le
  degree_le l := (h.degree_le l).trans hW
  total_le ω t ne := (h.total_le ω t ne).trans (add_le_add hm le_rfl)
  card_label := le_mag h.card_label ha
  counters_le l := (h.counters_le l).mono (le_mag le_rfl ha)
  check_le l k := (h.check_le l k).trans (Nat.cast_le.2 (le_mag le_rfl ha))

end Mosaic

end ThresholdCircuits
