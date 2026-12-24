import ShiftConjugacy.Obstruction
import ShiftConjugacy.Signs.Definitions
/-!
# The evidence that a filtered shift equivalence is not realizable

It consists of two corresponding pieces on which the sign is negative or the class is not 0. It is written with lists of
vertices and existential quantifiers, so that a program can search for it. `obstructed_iff` says that it is exact.
-/
namespace ShiftConjugacy
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `f` lists the piece of `v`, which is its component in A^l. Two cycles at `v` differ in length by `π`, so `π` is a
multiple of the period. -/
def ListsPiece (A : Matrix ι ι ℤ) (l π : ℕ) (v : ι) {n : ℕ} (f : Fin n → ι) : Prop :=
  (∃ k, (A ^ k) v v ≠ 0 ∧ (A ^ (k + π)) v v ≠ 0) ∧ Function.Injective f ∧
    ∀ i, (∃ x, f x = i) ↔ (A ^ l) v i ≠ 0 ∧ (A ^ l) i v ≠ 0

/-- The sign of R is negative, or its class in the obstruction group is not 0. -/
def FailsTest (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) : Prop :=
  EventuallyNonneg A (-R) ∨ Mixing A ∧ IsEquivalence A B R ∧ Ob.mk (orbits A) (residue A B R) ≠ 0

/-- R fails the test on two corresponding pieces. -/
def Obstructed (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) (l : ℕ) : Prop :=
  ∃ (v : ι) (w : κ) (π n m : ℕ) (f : Fin n → ι) (g : Fin m → κ), R v w ≠ 0 ∧ S w v ≠ 0 ∧ π ∣ l ∧
    ListsPiece A l π v f ∧ ListsPiece B l π w g ∧
    FailsTest ((A ^ π).submatrix f f) ((B ^ π).submatrix g g) (R.submatrix f g)

end ShiftConjugacy
