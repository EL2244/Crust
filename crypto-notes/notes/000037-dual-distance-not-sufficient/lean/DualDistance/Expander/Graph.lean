import DualDistance.Expander.Graph.Contraction
import DualDistance.Expander.Graph.Multipliers

/-!
# The graph of sites and hubs

Proposition 6.1, to which the algebra of the second construction is confined. The graph comes from a group of `2 × 2`
matrices of skew polynomials over the field `K` with `Q = r⁴` elements.

* `Skew`, `Generators`, `Sites` and `Size` build the graph and count its sites.
* `Multipliers` proves (a) and (b) by interpolation in low degree.
* `Series`, `Flow` and `Product` prove Lemma 6.2. From it, `Auxiliary` attaches a power series to each edge, and
  `Contraction` proves (c) from the orders of vanishing of these series.
-/

namespace DualDistance
open Skew

/-- **Proposition 6.1.** For `r ≥ 16` and every `m ≥ 1`, there are an `r⁴`-regular graph with `2 ^ Θ(m)` sites and a
space of functions on its sites with the properties (a), (b) and (c). -/
theorem exists_siteGraph (F : Type) {r m : ℕ} [Field F] [Fintype F] [SquareField F r] (hr : 16 ≤ r) (hm : 1 ≤ m) :
    ∃ (Γ : SiteGraph (r ^ 4)) (𝓜 : LinearCode F Γ.Site),
      2 ^ (m / 2) ≤ Γ.size ∧ Γ.size ≤ (r ^ 4) ^ (4 * m) ∧ Γ.HasMultipliers r 𝓜 := by
  have : NeZero m := ⟨by omega⟩
  let K := FiniteField.ExtensionOfDegree F 2
  have : QuarticField K r := ⟨SquareField.exists_eq_two_pow F, by
    rw [FiniteField.card_extension F two_ne_zero, SquareField.card_eq, ← pow_mul]⟩
  have number : Block K ≃ Fin ((r ^ 4) ^ 4) := Finite.equivFinOfCardEq Site.card_block
  refine ⟨graph K m, multipliers F K m, le_trans ?_ Site.le_card, Site.card_le,
    dimOn_multipliers_le hr, ⟨fun g => number (Site.position g), fun X φ => ?_⟩, graph_contracts hr⟩
  · have : 16 ^ 4 ≤ r ^ 4 := by gcongr
    exact (Nat.pow_le_pow_right two_pos (m.div_le_self 2)).trans (Nat.pow_le_pow_left (by omega) m)
  · simpa [Equiv.eq_symm_apply] using exists_multiplier hr (number.symm X) φ

end DualDistance
