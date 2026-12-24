import PlantedClique.Parameters
import Shared.LinearAlgebra.GrowthTactic

/-!
# Large parameters

The protocol is correct for all admissible parameters. Its security is asymptotic: the pattern is fixed, and `n` grows.
-/

noncomputable section

namespace PlantedClique.Params

open Filter

/-- With this filter, `∀ᶠ L in large` reads "for all parameters with a large enough `n`". -/
def large : Filter Params := comap Params.n atTop

theorem eventually_n {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) : ∀ᶠ L in large, P L.n := tendsto_comap.eventually h

theorem eventually_m {P : ℕ → Prop} (h : ∀ᶠ m in atTop, P m) : ∀ᶠ L in large, P L.m :=
  (eventually_n (eventually_forall_ge_atTop.2 h)).mono fun L all => all _ L.n_le_m

theorem eventually_ℓ {P : ℕ → Prop} (h : ∀ᶠ ℓ in atTop, P ℓ) : ∀ᶠ L in large, P L.ℓ := by
  obtain ⟨ℓ₀, h⟩ := eventually_atTop.1 h
  filter_upwards [eventually_n (eventually_ge_atTop (2 ^ ℓ₀))] with L large
  exact h _ ((Nat.pow_le_pow_iff_right one_lt_two).1 (by rwa [n] at large))

theorem eventually_le_ν (c : ℕ) : ∀ᶠ L in large, c ≤ L.ν :=
  (eventually_ℓ (eventually_ge_atTop c)).mono fun L le => le.trans L.ℓ_le_ν

/-- The number `ν` is polylogarithmic. -/
theorem eventually_ν_pow_le (c : ℕ) : ∀ᶠ L in large, L.ν ^ c ≤ L.n := by
  simpa only [ν, n] using eventually_ℓ (P := fun ℓ => (ℓ ^ 4) ^ c ≤ 2 ^ ℓ) (by growth)

/-- The number `tiny` is negligible. -/
theorem eventually_tiny_le (c : ℕ) : ∀ᶠ L in large, L.tiny ≤ 1 / (L.n : ℝ) ^ c :=
  (eventually_ℓ (eventually_ge_atTop (100 * c))).mono fun L => L.tiny_le_one_div_n_pow

end PlantedClique.Params
