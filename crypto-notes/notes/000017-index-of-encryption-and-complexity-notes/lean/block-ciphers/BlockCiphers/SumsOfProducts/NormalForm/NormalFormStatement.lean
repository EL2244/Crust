import Mathlib
import Foundations.Circuit.ClassW
import Foundations.Program.Nodes
import Foundations.Extra

/-! A linear window is a list of linear forms in the input bits. The proposition `NfStatement` asserts that, for one
family of short linear windows, every function in the class `InW` is a sum of products with one factor per window. A
branching program computes each factor from its window and some additional bits. -/

open scoped Classical

noncomputable section

namespace Pke

/-- A family of `l` linear windows on the letters `X`, each consisting of `s` forms. -/
structure NfData (X : Type) (l s : ℕ) where
  /-- the linear map whose coordinates are the forms of a window -/
  window : Fin l → (X → F2) →ₗ[F2] (Fin s → F2)

/-- Each function of class W (the predicate `InW`) of the letters and of at most `ny` additional bits is a
sum, over `2 ^ h` names, of products with one table per window; every table is computed from the window
and the additional bits by a program of size `S`. -/
def NfData.Spec {X : Type} [Fintype X] {l s : ℕ} (d : NfData X l s) (r n m ny h S : ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ ny → ∀ f : (X → F2) × (Y → F2) → F2, InW f r n m →
    ∃ χ : (Fin h → F2) → Fin l → (Fin s → F2) × (Y → F2) → F2, (∀ ν j, HasProg (χ ν j) S) ∧
      ∀ x y, f (x, y) = ∑ ν, ∏ j, χ ν j (d.window j x, y)

/-- Statement of the normal form theorem. -/
def NfStatement : Prop :=
  ∀ r A : ℕ, ∃ e t₀ : ℕ, 0 < e ∧ ∀ t ≥ t₀, ∀ (X : Type) [Fintype X], t ≤ Fintype.card X → Fintype.card X ≤ t ^ A →
    ∃ s : ℕ, s ^ e * t ≤ Fintype.card X ^ e ∧
      ∃ d : NfData X t s, d.Spec r (t ^ A) t (t ^ A) (t ^ 2) (2 ^ t ^ 3)

end Pke
