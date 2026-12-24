import AnyHardCode.Exponential.Layouts.Definition
import Shared.Probability.Concentration.CountingEvents

/-! # Random layouts (Definition 12.4)

The anchors are uniform, and each column gets an independent label. This is a scalar and a tag, which has a kind below `A` and a
number below `B`. The columns of kind 0 are free, and those of kind 1 go to the cell with their number. So the paper's `α` is
`1 / A`, and its `ρ` is `1 / (A B)`. -/

noncomputable section
namespace AnyHardCode.Layout
open Finset

variable {F : Type} [Field F] {n A B : ℕ}

/-- A kind and a number. -/
abbrev Tag (A B : ℕ) : Type := Fin A × Fin B

/-- The tag has the kind `k`. -/
abbrev Tag.HasKind (k : ℕ) (t : Tag A B) : Prop := t.1.val = k

/-- The tag puts its column in the cell `j`. -/
abbrev Tag.InCell (j : ℕ) (t : Tag A B) : Prop := t.HasKind 1 ∧ t.2.val = j

/-- The label of a column. -/
abbrev Label (F : Type) [Field F] (A B : ℕ) : Type := Fˣ × Tag A B

/-- The layout with given anchors and labels. -/
def ofLabels (y : ℕ) (anchor : Fin 13 → Fin n) (ω : Fin n → Label F A B) : Layout F n y where
  scalar i := (ω i).1
  anchor := anchor
  cell j := {i | (ω i).2.InCell j}
  free := {i | (ω i).2.HasKind 0}

/-- Independent uniform labels. -/
abbrev labels (F : Type) [Field F] [Finite F] (n A B : ℕ) [NeZero A] [NeZero B] : Law (Fin n → Label F A B) :=
  (unif (Label F A B)).iid (Fin n)

/-- A random layout. Its cells are just large enough for domains of `ℓ` columns. -/
def random (F : Type) [Field F] [Finite F] (n y ℓ A : ℕ) [NeZero n] [NeZero A] : Law (Layout F n y) :=
  ((unif (Fin 13 → Fin n)).prod (labels F n A (n / A ^ (ℓ + 3) + 1))).map fun r => ofLabels y r.1 r.2

/-! ## The tag of one column -/

variable [NeZero A] {j k : ℕ}

theorem pr_val_eq (h : k < A) : (unif (Fin A)).pr (·.val = k) = 1 / A := by
  simpa [Fin.ext_iff] using pr_unif_eq (⟨k, h⟩ : Fin A)

variable [NeZero B]

theorem pr_hasKind (h : k < A) : (unif (Tag A B)).pr (Tag.HasKind k) = 1 / A :=
  (pr_unif_fst fun a : Fin A => a.val = k).trans (pr_val_eq h)

theorem pr_inCell (hA : 1 < A) (hj : j < B) : (unif (Tag A B)).pr (Tag.InCell j) = 1 / A * (1 / B) := by
  rw [← pr_val_eq hA, ← pr_val_eq hj, ← pr_unif_and]

end AnyHardCode.Layout
