import Vrf.Lattice.Statement.Draw
import Vrf.Lattice.Proof.Streams.Plan
/-! # The draw of an attempt against the exact draw, step by step -/
noncomputable section
namespace Vrf.Lattice.Draw
open Vrf.Lattice.Streams
variable (P : Params)

def widths : TableGauss.Widths := ⟨8 * P.coin, P.var, P.κ, P.L1.lam, P.L2.lam⟩
/-- The errors of the coefficients add. -/
def Adds : Prop := ∀ (P : Params) (c z m₁ m₂ : ℝ), Long P → TableGauss.Kinds (widths P) c z m₁ m₂ →
  Close P (P.T * c + 256 * P.n0 * z + 256 * (P.L1.ℓ + 1) * P.n1 * m₁ + 256 * (P.L2.ℓ + 1) * P.n2 * m₂)
/-- The four sets. -/
def Sets : Prop := Close cat1 (1.158 / 2 ^ 104) ∧ Close cat3 (1.088 / 2 ^ 103) ∧ Close cat5 (1.325 / 2 ^ 103) ∧
  Close tight (1.294 / 2 ^ 136)
end Vrf.Lattice.Draw
