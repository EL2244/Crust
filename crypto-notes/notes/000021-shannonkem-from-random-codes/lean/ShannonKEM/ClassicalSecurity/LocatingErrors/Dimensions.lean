import ShannonKEM.ClassicalSecurity.LocatingErrors.Inequalities
/-!
# The shape of a public key or a ciphertext

Both consist of syndromes `(u, 0) + C v` of secret vectors `(u, v)` under one matrix `C`.
-/
namespace ShannonKEM

/-- The dimensions of several syndromes under one matrix. -/
structure Dimensions where
  /-- The length of `u`. -/
  a : ℕ
  /-- The matrix has `a + x` rows. -/
  x : ℕ
  /-- The length of `v`, and the number of columns. -/
  b : ℕ
  /-- The weight of a secret vector. -/
  t : ℕ
  /-- The number of syndromes. -/
  l : ℕ

/-- The gates that compute all the syndromes from the matrix. -/
def Dimensions.gatesForSyndromes (P : Dimensions) : ℕ := P.l * ((P.a + P.x) * (P.b * 2 + 1))

end ShannonKEM
