import ParamCounts.FamilyDefinitions
import PolyMultipliers.OracleProofDefinitions
/-! Definitions for the seed multipliers and their errors. -/
open Finset Polynomial
namespace SeedParamCount
variable {B W : Type} [Field B] {ρ w : ℕ}

/-- Seeds: `z_i = ∑_j ξ_j α_j^(e i) X_j` for `χ j = (ξ_j, α_j)`; `e` numbers the rows from 0. -/
noncomputable def seedMult (Xb : Fin ρ → B[X]) (e : W → Fin w) (χ : Fin ρ → B × B) (i : W) : B[X] :=
  ∑ j, C ((χ j).1 * (χ j).2 ^ (e i : ℕ)) * Xb j

/-- `Γ = max(2 N d₂ n / (A - N + 1), n d₃)`. -/
noncomputable def gam (n N A d₃ d₂ : ℕ) : ℝ := max (2 * N * d₂ * n / (A - N + 1)) (n * d₃)

/-- `ε_z = (d₂ + 1) d₁ d₂ Γ^(ρ-1) max(Γ, w^ρ) / Q^ρ`, with `d₃ = w`. -/
noncomputable def epsSeeds (Q n N A w ρ d₁ d₂ : ℕ) : ℝ :=
  (d₂ + 1) * d₁ * d₂ * (gam n N A w d₂ ^ (ρ - 1) * max (gam n N A w d₂) (w ^ ρ)) / Q ^ ρ

end SeedParamCount
