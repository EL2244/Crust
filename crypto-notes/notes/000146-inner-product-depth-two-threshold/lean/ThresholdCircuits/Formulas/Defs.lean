import Mathlib

/-!
# The measure of cost

We measure an integer function by the arithmetic formulas that compute it. A formula reads cells, which hold natural
numbers, and it may sum over the content of a new cell. Its *degree* is the work that goes into one term of the sum,
like the number of nodes of a network. Its *size* bounds the tables, so the logarithm of the size is like the number of
bits at a node. A sum over many alternatives costs size but no degree. This takes the place of the paper's networks that
sum over all outcomes.
-/

namespace ThresholdCircuits

/-- `IsFormula s m f`: a formula of size at most `s` and degree at most `m` computes `f`. Numbers are written in
unary. -/
inductive IsFormula : {ι : Type} → ℕ → ℕ → ((ι → ℕ) → ℤ) → Prop
  | const {ι : Type} (c : ℤ) : IsFormula (max c.natAbs 1) 1 fun _ : ι → ℕ => c
  | test {ι : Type} (i : ι) (a : ℕ) : IsFormula (a + 1) 1 fun x : ι → ℕ => if x i = a then 1 else 0
  | add {ι : Type} {s s' m : ℕ} {f g : (ι → ℕ) → ℤ} :
    IsFormula s m f → IsFormula s' m g → IsFormula (s + s') m fun x => f x + g x
  | mul {ι : Type} {s s' m m' : ℕ} {f g : (ι → ℕ) → ℤ} :
    IsFormula s m f → IsFormula s' m' g → IsFormula (s + s') (m + m') fun x => f x * g x
  | sum {ι : Type} {s m : ℕ} {f : (Option ι → ℕ) → ℤ} (n : ℕ) :
    IsFormula s m f → IsFormula (s + n) (m + 1) fun x : ι → ℕ => ∑ a ∈ Finset.range n, f fun o => o.elim a x
  | mono {ι : Type} {s s' m m' : ℕ} {f : (ι → ℕ) → ℤ} : IsFormula s m f → s ≤ s' → m ≤ m' → IsFormula s' m' f

/-- A formula of size `s` and degree `m` computes `f ω` from the numbers `cells ω`. -/
def Cheap {Ω ι : Type} (cells : Ω → ι → ℕ) (s m : ℕ) (f : Ω → ℤ) : Prop :=
  ∃ g, IsFormula s m g ∧ ∀ ω, f ω = g (cells ω)

/-- A way to store a letter of the alphabet `A` in `length` cells, each holding a number below `base`. -/
structure Code (A : Type) where
  length : ℕ
  base : ℕ
  equiv : A ≃ (Fin length → Fin base)

/-- The cells that store a family of letters. -/
def Code.cells {A ι : Type} (code : Code A) (x : ι → A) (p : ι × Fin code.length) : ℕ := code.equiv (x p.1) p.2

end ThresholdCircuits
