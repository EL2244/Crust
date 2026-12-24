import Mathlib
import ThreeXors.Pads.Tree.DefinitionOfPads

/-! # Families of pads

The reductions use many arrays of pads at once, each with its own window and cuts. `Pads` is a choice of such a family,
and it exists whenever the mask system has pads (`PadTree.Holds.pads`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

variable {X : Type} [Fintype X] [DecidableEq X]

/-- One (s, ε)-pad of Definition 18.10 for each `x : F`, with the window `D x` and the cuts `S x`. All of them have the
rows `A` and the columns `B`. -/
structure Pads (T : PadTree X) {F : Type} (D : F → Finset X) (S : F → T.Node → Finset X) (A B : Type) [Finite A]
    [Finite B] (size s : ℕ) (ε : ℝ) : Type where
  /-- The first factors, which the entries in a row share. -/
  P : F → T.Key → T.Node → A → Table X
  /-- The second factors, which the entries in a column share. -/
  Q : F → T.Key → T.Node → B → Table X
  P_mem : ∀ x k y a, P x k y a ∈ Bl (T.win (D x) (S x) y 0)
  Q_mem : ∀ x k y b, Q x k y b ∈ Bl (T.win (D x) (S x) y 1)
  P_circ : ∀ x, HasCirc (P x) size
  Q_circ : ∀ x, HasCirc (Q x) size
  /-- With uniform masks added, the array looks like uniform tables that are blind to `D x`. -/
  hides : ∀ x, (law fun (p : T.Key × (A × B → T.mask (D x))) (i : A × B) =>
    (p.2 i : Table X) + ∑ y, P x p.1 y i.1 * Q x p.1 y i.2) ≈[s, ε]
      law fun (t : A × B → Bl (D x)) (i : A × B) => (t i : Table X)

variable {T : PadTree X} {F A B I : Type} {D : F → Finset X} {S : F → T.Node → Finset X} {idx size s : ℕ} {ε : ℝ}

/-- A mask system that has pads has them for every family of windows and cuts. -/
theorem PadTree.Holds.pads [Fintype A] [Fintype B] (h : T.Holds idx size s ε) (D : F → Finset X)
    (S : F → T.Node → Finset X) (hA : Fintype.card A ≤ 2 ^ idx) (hB : Fintype.card B ≤ 2 ^ idx) :
    Nonempty (Pads T D S A B size s ε) := by
  choose P Q h₁ h₂ h₃ h₄ h₅ using fun x => h (D x) (S x) A B hA hB
  exact ⟨⟨P, Q, h₁, h₂, h₃, h₄, h₅⟩⟩

variable [Finite A] [Finite B]

/-- The entry `(a, b)` of the pad `x` without its mask: the sum of its products at the key `k`. -/
def Pads.diag (p : Pads T D S A B size s ε) (x : F) (k : T.Key) (a : A) (b : B) : Table X :=
  ∑ y, p.P x k y a * p.Q x k y b

end Pke.Keys
