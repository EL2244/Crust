import Shared.LinearAlgebra.GrowthTactic

/-! # Polynomials are eventually below `2 ^ n` -/

namespace LpnObfuscation
open Filter Shared

theorem eventually_le_two_pow (p : ℕ → ℕ) (hp : PolyBounded p := by fun_prop) : ∀ᶠ n in atTop, p n ≤ 2 ^ n := by
  have bounded : PolyBounded p := hp
  growth

end LpnObfuscation
