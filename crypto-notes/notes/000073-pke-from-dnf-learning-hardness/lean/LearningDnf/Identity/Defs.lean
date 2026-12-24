import LearningDnf.Background.Cylinders

/-! # The shape of the identity that shortens the pointers -/

noncomputable section
namespace LearningDnf
open Pke

/-- An identity for K lookups, whose tables depend on T blocks y. Pointers and blocks have f bits. The product of the
lookups is a sum of 2^r single lookups, each at a digest of μ bits that is linear in the pointers, plus 2^r cylinder
intersections. Each entry of the new tables is computed from the old tables by a circuit of size 2^size. -/
structure Identity (K f T μ r size : ℕ) : Type where
  digest : V r → (Fin T → V f) → (Fin K → V f) →ₗ[F2] V μ
  table : (Fin K → V f → (Fin T → V f) → F2) → V r → (Fin T → V f) → V μ → F2
  circuit : LocalCirc table (2 ^ size)
  remainder : ∀ S q, IsCylinderSum (2 ^ r) fun y => ∏ k, S k (q k) y + ∑ i, table S i y (digest i y q)

/-- There are identities for K lookups with overhead τ, at all block lengths from z to 2n. The number T of blocks is small
enough for the scheme to absorb cylinder intersections in 2T blocks with the same overhead. -/
def Identities (K z n τ : ℕ) : Prop := ∃ T, 0 < T ∧ 2 ^ (256 * ((T + T).log2 + 2) ^ 3) ≤ τ ∧
  ∀ f, z ≤ f → f ≤ 2 * n → Nonempty (Identity K f T (τ * f) (τ * z) (τ * n))

end LearningDnf
