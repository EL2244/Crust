import LayoutProtocol.ProtocolDefs
/-! The test with sample points ξ_j in place of the modulus M, as in Theorem L of
notes/short-proofs/folded-row-per-level.md. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer
/-- The test at x: x is no ξ_j, and z(x) = R'·u + m(x) τ Σ γ_j (Σ α_j^i u_i - v_j)/(x - ξ_j);
o j = (ξ_j, α_j). -/
def AgrL {B K : Type} [Field B] [Field K] [Algebra B K] {ℓ w : ℕ} (τ : K →ₗ[B] B) (o : Fin ℓ → K × K)
    (v γ : Fin ℓ → K) (m : B[X]) (R' : Fin w → B[X]) (z : B[X]) (x : B) (u : Fin w → B) : Prop :=
  (∀ j, algebraMap B K x ≠ (o j).1) ∧ z.eval x = ∑ i, (R' i).eval x * u i +
    m.eval x * τ (∑ j, γ j * ((∑ i, u i • (o j).2 ^ (i : ℕ) - v j) / (algebraMap B K x - (o j).1)))
end ClaimLayer
