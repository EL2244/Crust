import AffineExtractors.Folded
import AffineExtractors.Ladder.Rung

/-!
# The recursive extractor

Construction A.3. No election is held. The seeds come from a smaller copy of the extractor, applied to a few shorter
linear images of the input. Then every seed contributes one summand, and the summands all differ in degree.

The summands are numbered by increasing degree, and each rung of the ladder pads its own input to a prime length.
-/

noncomputable section

namespace AffineExtractors

/-- The size of the recursive extractor: a seed has `χ` bits, and the output is as long as `r` seeds. -/
structure Recursion where
  χ : ℕ
  r : ℕ

namespace Recursion

variable (C : Recursion) {l : ℕ}

/-- The length of the output. -/
def m : ℕ := C.r * C.χ
/-- The dimension that a good seed keeps. -/
def e : ℕ := C.m ^ 38
/-- The number of recursive calls. They give `K' = K r` seeds. -/
def K : ℕ := 4 * C.m * C.χ
def T : ℕ := 24 * C.K * C.m
/-- The input at level `j` consists of this many elements of the field, so it has `l_j = width j * χ` bits. -/
def width (j : ℕ) : ℕ := 4 * C.e * C.m ^ j
/-- Level `j` uses the ladder from `R j` upwards. -/
def R (j : ℕ) : ℕ := 8 * C.T ^ 2 * (2 * C.χ) ^ j

/-- An output, cut into seeds. -/
def split (v : BitString C.m) (p : Fin C.r) : BitString C.χ := fun i => v (finProdFinEquiv (p, i))

/-- The sum (A.2), for given outputs `ζ` of the recursive calls. -/
def combine (R : ℕ) (ζ : Fin C.K → BitString C.m) (y : BitString l) : BitString C.m :=
  ∑ i : Fin (C.K * C.r), rung C.m C.T (R + i) (folded C.e (C.split (ζ i.divNat) i.modNat) y)

/-- `AExt_j`. -/
def level : ∀ j, BitString (C.width j * C.χ) → BitString C.m
  | 0, y => rung C.m C.T (C.R 0) y
  | j + 1, y => C.combine (C.R (j + 1)) (fun b => level j (window C.χ (C.width j) b y)) y

end Recursion

end AffineExtractors
