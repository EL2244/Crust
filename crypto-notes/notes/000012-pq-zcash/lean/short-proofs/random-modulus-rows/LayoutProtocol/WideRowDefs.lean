import LayoutProtocol.ProtocolDefs
/-! Rows over F_2 ⊂ F_(2^32) ⊂ F_(2^128): constants 4, 7, 8, 8, 226, Δ = k + 29. -/
namespace ClaimLayer
/-- The inequalities of a row; ε_7 carries the factor 1 + 2^(-fb) of the draw. -/
structure Row.Holds32 (r : Row) : Prop where
  sizes : Sizes (2 ^ 32) (2 ^ 128) r.ℓ 32 4 r.μ r.k₀ r.As (r.ρ - 1) 8
  pos : 0 < r.ρ ∧ 0 < r.ep ∧ 0 < r.s
  hide : 2 * r.s + r.t ≤ r.μ * r.k₀
  e1 : epsLong (2 ^ 32) r.ℓ (r.μ * r.k₀ + 32 * 4 * r.μ) r.As (r.ρ - 1) (r.ep / 2 ^ 140)
    (colN (2 ^ 128) r.dd r.s (r.μ * r.k₀ + 2 * (32 * 4 * r.μ) + 2 * (r.ρ - 1))) ≤ bits r.b1
  e6 : eps6 (2 ^ 32) (2 ^ 128) r.ℓ r.k₀ r.μ r.As (r.ρ - 1) 32 4 (r.ep / 2 ^ 140) (2 ^ 128 - 2 ^ 64) ≤
    bits r.b6
  e7 : (1 + 1 / 2 ^ r.fb) * eps7 r.ℓ r.As r.t ≤ bits r.b7

def rowsWide : List Row := [
  ⟨4, 1619, 256, 29, 9123, 1271, 679, 8388608, 119500, 116000, 111500, 131072, 19⟩,
  ⟨8, 1614, 256, 37, 16232, 2175, 1161, 2097152, 119500, 116000, 111500, 131072, 19⟩]
end ClaimLayer
