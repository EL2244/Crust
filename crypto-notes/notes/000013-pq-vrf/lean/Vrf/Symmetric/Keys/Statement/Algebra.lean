import Mathlib
/-! # Exactness at zero (designs/d-symmetric/proofs.md, section 4) -/
noncomputable section
namespace Vrf.Symmetric.Keys
open MvPolynomial

/-- **Exactness at zero,** in a field of 256 elements. The pair of checks holds for `t = s^254` alone. With a norm hint one check
does, for any hint, and some hint in the subfield of 16 elements passes. -/
def ExactAtZero : Prop := ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 256 → ∀ s : F,
  (∀ t, s ^ 2 * t = s ∧ s * t ^ 2 = t ↔ t = s ^ 254) ∧ (∀ ν, s ^ 2 * (ν * s ^ 16) = s → ν * s ^ 16 = s ^ 254) ∧
  ∃ ν, ν ^ 16 = ν ∧ s ^ 2 * (ν * s ^ 16) = s
end Vrf.Symmetric.Keys
