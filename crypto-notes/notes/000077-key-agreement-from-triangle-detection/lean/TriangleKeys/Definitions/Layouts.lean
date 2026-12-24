import TriangleKeys.Definitions.Construction

/-!
# Layouts (Section 8.1)

The three square matrices become any number of tables of any dimensions. The statements about Construction 2.1 do not use
this file.
-/

noncomputable section
namespace TriangleKeys
open Complexity Filter Finset

/-- The part of **Definition 8.1** that does not depend on `n`. There are `k` classes of vertices and `h + 1` tables, and the
table `f` has a coordinate for each class in `A f`. -/
structure Pattern where
  (k h : ℕ)
  A : Fin (h + 1) → Finset (Fin k)
  covers : ∀ p, ∃ f, p ∈ A f

/-- The rest of **Definition 8.1.** A vertex consists of a block and a position, which are strings of bits. Some bits of the
positions in the classes of the first table are selected, and these form an index. -/
structure Layout (P : Pattern) where
  (blockBits positionBits : Fin P.k → ℕ)
  indexBits : ℕ
  selected : Fin indexBits → Σ p, Fin (positionBits p)
  selected_injective : Function.Injective selected
  selected_mem : ∀ j, (selected j).1 ∈ P.A 0

namespace Layout
variable {P : Pattern} (Λ : Layout P)

abbrev Block (p : Fin P.k) : Type := Str (Λ.blockBits p)
abbrev Position (p : Fin P.k) : Type := Str (Λ.positionBits p)
abbrev Vertex (p : Fin P.k) : Type := Λ.Block p × Λ.Position p

/-- Tables with the dimensions of an input. The table `f` has an entry for each choice of a vertex in every class of `A f`. -/
abbrev Input (Entry : Type) : Type := ∀ f, (∀ p : P.A f, Λ.Vertex p) → Entry

/-- **The problem of the layout:** can one choose a vertex in each class so that all the tables are 1? -/
def HasSolution (e : Λ.Input F2) : Prop := ∃ v : ∀ p, Λ.Vertex p, ∀ f, e f (fun p => v p) = 1

/-- The table `f` of an instance (**Definition 8.2**) has an entry for each choice of a position in every class of `A f`. -/
abbrev Table (f : Fin (P.h + 1)) : Type := (∀ p : P.A f, Λ.Position p) → 𝕂 Λ.indexBits

/-- The selected bits of a tuple of positions. -/
def index (x : ∀ p, Λ.Position p) : Str Λ.indexBits := fun j => x (Λ.selected j).1 (Λ.selected j).2

/-- The sum in the value (8.1) of the index `i`. -/
def sum (T : ∀ f, Λ.Table f) (i : Str Λ.indexBits) : 𝕂 Λ.indexBits :=
  ∑ x with Λ.index x = i, ∏ f, T f fun p => x p

/-- **Construction 8.4** for this layout. -/
def protocol := merkle Λ.sum

/-- **Definition 8.7.** The cross term of the blocks `b` and the index `i`, when a mask `U` takes the place of the table `f`. -/
def crossTerm (f : Fin (P.h + 1)) (U : Λ.Table f) (G : Λ.Input (𝕂 Λ.indexBits)) (b : ∀ p, Λ.Block p) (i : Str Λ.indexBits) :
    𝕂 Λ.indexBits :=
  ∑ x with Λ.index x = i, U (fun p => x p) * ∏ g with g ≠ f, G g fun p => (b p, x p)

end Layout

/-- The hypotheses of Corollary 8.10 on a family of layouts, one for each `n`. -/
structure HasExponents {P : Pattern} (m : Model) (Λ : ℕ → Layout P) (q ν γ : ℝ) : Prop where
  /-- The dimensions and the selected bits can be computed from `n` in time `Õ(1)`. -/
  computable : PolyTime fun n : Binary ℕ =>
    ((Λ n.val).blockBits, (Λ n.val).positionBits, (Λ n.val).indexBits, (Λ n.val).selected)
  /-- The number of indices is at least a power of `n`. -/
  indices : ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ δ ≤ 2 ^ (Λ n).indexBits
  /-- There are `Õ(n ^ q)` tuples of blocks. -/
  blocks : SoftO q fun n => Nat.card (∀ p, (Λ n).Block p)
  /-- An instance has `Õ(n ^ ν)` entries. -/
  entries : ∀ f, SoftO ν fun n => Nat.card (∀ p : P.A f, (Λ n).Position p)
  /-- The *evaluation cost,* that of the sums for one party's indices, is `Õ(n ^ ν)`. -/
  evaluation : Implemented m ν fun n (p : (∀ f, (Λ n).Table f) × (Place (Λ n).indexBits → Str (Λ n).indexBits)) =>
    .pure fun π => (Λ n).sum p.1 (p.2 π)
  /-- The *masking cost,* that of all the cross terms of a mask, is `Õ(n ^ γ)`. -/
  masking : ∀ f, Implemented m γ fun n (p : (Λ n).Table f × (Λ n).Input (𝕂 (Λ n).indexBits)) =>
    .pure ((Λ n).crossTerm f p.1 p.2)

end TriangleKeys
