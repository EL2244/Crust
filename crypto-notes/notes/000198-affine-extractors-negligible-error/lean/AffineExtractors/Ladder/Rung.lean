import AffineExtractors.Fields
import AffineExtractors.Sources

/-!
# The rungs of the ladder
-/

namespace AffineExtractors

/-- The extractor of degree `2R + 3` for strings of `l` bits: pad the string to a prime length, apply the polynomial
`P`, and keep the first `m` coordinates. -/
noncomputable def rung {l : ℕ} (m T R : ℕ) (y : BitString l) : BitString m :=
  resize m ((primeField l).bitsP T R (resize _ y))

end AffineExtractors
