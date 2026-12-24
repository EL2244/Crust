import ThreeXors.IndependentFactors.QuadraticGenerator.GeneratorFromComponents
import ThreeXors.IndependentFactors.Share.ConditionsOnWindows

/-! # Generator families

Definition 21.33. Invariance under shifts needs many generators. For every set S of coordinates there should be one
whose factors respect the cut S on a part of the coordinates, and generators with different names should have
overlapping windows. `CutLaw` lists these requirements, and `WindowsAtPrescribedCut` meets them. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

/-- A role is the summand Y₀ (`none`) or one factor of the product of a type. -/
abbrev Role (Ty : Type) : Type := Option (Ty × Fin 2)

/-- The coordinates outside the cut if `a = 0`, and those inside the cut otherwise. -/
def cutSide {X : Type} [Fintype X] [DecidableEq X] (S : Finset X) (a : Fin 2) : Finset X := if a = 0 then Sᶜ else S

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X]

/-- A generator family of term width `size` (Definition 21.33): windows `win` for every source, name and cut. The
terms that witness (Gen-cut) and (Gen-large) are part of the data. -/
structure CutLaw (σ : System Nd C X) (Src Ty Cmp : Type) : Type where
  /-- The pool of literals of a source. -/
  own : Src → Lit Nd C → Prop
  /-- The term width. -/
  size : ℕ
  /-- The literal on whose set the factors of a type respect the cut. -/
  cell : Src → Ty → Lit Nd C
  /-- The window of each component, for a source, a name and a cut. -/
  win : Src → (C.Area → C.Chunk) → Finset X → Role Ty × Cmp → Finset X
  /-- The term for (Gen-cut), made of nodes and the literal of the type. -/
  core : Src → (C.Area → C.Chunk) → Finset X → Ty × Fin 2 → Cmp → Finset (Lit Nd C)
  /-- The term for (Gen-large), made of nodes and literals of the pool. -/
  term : Src → (C.Area → C.Chunk) → Finset X → Role Ty × Cmp → Finset (Lit Nd C)
  /-- (Gen-pools): the pools of different sources do not conflict. -/
  apart : Pairwise fun so so' => Apart (own so) (own so')
  own_cell : ∀ so ty, own so (cell so ty)
  core_fresh : ∀ so n S r w, Fresh (· = cell so r.1) size (core so n S r w)
  /-- (Gen-cut): within the set of a short term, a window of a factor contains its side of the cut. -/
  core_subset : ∀ so n S r w, σ.meet (core so n S r w) ∩ cutSide S r.2 ⊆ win so n S (some r, w)
  term_fresh : ∀ so n S c, Fresh (own so) size (term so n S c)
  /-- (Gen-large): every window contains the set of a short term. -/
  term_subset : ∀ so n S c, σ.meet (term so n S c) ⊆ win so n S c
  /-- (Gen-names): so does the intersection of two windows of one source with different names. -/
  pair : ∀ so n n' S S' c c', n ≠ n' → Inside σ (own so) (2 * size) .univ (win so n S c ∩ win so n' S' c')

namespace CutLaw
variable {σ : System Nd C X} {Src Ty Cmp : Type} (L : CutLaw σ Src Ty Cmp)

/-- (Gen-large): every window is large for the pool of its source. -/
theorem short (so n S c) : Inside σ (L.own so) L.size .univ (L.win so n S c) :=
  ⟨_, L.term_fresh so n S c, Finset.inter_subset_right.trans (L.term_subset so n S c)⟩

/-- The generator for a source, a name and a cut. -/
def law (so : Src) (n : C.Area → C.Chunk) (S : Finset X) : Quadratic X Ty (Role Ty × Cmp) := ⟨Prod.fst, L.win so n S⟩

/-- The family is secure: each of its generators is. -/
def Holds [Fintype Ty] [Fintype Cmp] (s : ℕ) (ε : ℝ) : Prop := ∀ so n S, (L.law so n S).HoldsOn ∅ s ε

end CutLaw

end Pke.IndependentFactors
