import RangeAvoidance.Definitions
import Shared.Algebra.Polynomial.Lagrange
import Shared.Complexity.Math.F2

/-!
# Tables as polynomials

A basis `b 0, b 1, …` of a field of characteristic two makes each string a point of the field. The positions of a table
then form a subspace, and three more bits choose among eight of its cosets. A table on one coset extends to a
polynomial of degree less than `2 ^ h`, whose values on all eight are a Reed–Solomon codeword (Section 10).
-/

noncomputable section

namespace RangeAvoidance

open Complexity Polynomial

variable {F : Type} [Field F] [Algebra F2 F] {h n : ℕ}

/-- A field that contains `F₂` has characteristic two. -/
scoped instance charP_two : CharP F 2 := charP_of_injective_algebraMap' F2 2

/-- The point with the coordinates `x`. -/
def point (b : ℕ → F) (x : Str n) : F := ∑ t : Fin n, x t • b t.val

/-- The first `n` elements of `b` are linearly independent over `F₂`. -/
def Independent (b : ℕ → F) (n : ℕ) : Prop := LinearIndependent F2 fun t : Fin n => b t.val

/-- The vanishing polynomial of the span of `b 0, …, b (t - 1)`. -/
def vanishing (b : ℕ → F) : ℕ → F[X]
  | 0 => X
  | t + 1 => vanishing b t * (vanishing b t + C ((vanishing b t).eval (b t)))

/-- The polynomial of degree less than `2 ^ h` that has the values `T` on the coset `s`. -/
def extension (b : ℕ → F) (s : Str 3) (T : Str h → F) : F[X] :=
  Lagrange.interpolate Finset.univ (fun a : Str h => point b (Fin.append a s)) T

/-- The value at `y` of the multilinear polynomial with the coefficients `M`. Every polynomial of degree less than `2 ^ h` is
a multilinear polynomial in the first `h` vanishing polynomials. -/
def multilinear (M : Str h → F) (y : Fin h → F) : F := ∑ x : Str h, M x * ∏ t, if x t = 1 then y t else 1

end RangeAvoidance
