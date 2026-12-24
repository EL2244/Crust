import DualDistance.Background.InformationSets

/-!
# Sites and hubs

The vocabulary of Proposition 6.1, which is all that the random part of the construction knows of the algebraic part.
-/

noncomputable section
namespace DualDistance
open Finset

/-- A `Q`-regular bipartite graph between *sites* and *hubs*. -/
structure SiteGraph (Q : ℕ) where
  Site : Type
  Hub : Type
  [fintypeSite : Fintype Site]
  [fintypeHub : Fintype Hub]
  [decidableEqSite : DecidableEq Site]
  [decidableEqHub : DecidableEq Hub]
  /-- The neighbours of a site. -/
  hubs : Site → Finset Hub
  card_hubs : ∀ g, #(hubs g) = Q
  card_sites : ∀ v, #{g | v ∈ hubs g} = Q

namespace SiteGraph
attribute [instance] fintypeSite fintypeHub decidableEqSite decidableEqHub
variable {Q : ℕ} (Γ : SiteGraph Q)

/-- The neighbours of a hub. -/
def sites (v : Γ.Hub) : Finset Γ.Site := {g | v ∈ Γ.hubs g}

/-- The number `n` of sites. -/
def size : ℕ := Fintype.card Γ.Site

/-- Averaging over neighbours multiplies the squared norm of a function on at most `n / Q` hubs by at most `ρ`. -/
def ContractsSmallSets (ρ : ℝ) : Prop :=
  ∀ (T : Finset Γ.Hub) (φ : Γ.Hub → ℝ), Q * #T ≤ Γ.size → (∀ v ∉ T, φ v = 0) →
    ∑ g, ((∑ v ∈ Γ.hubs g, φ v) / Q) ^ 2 ≤ ρ * ∑ v, φ v ^ 2

/-- The three properties in Proposition 6.1 of a graph and a space `𝓜` of functions on its sites. -/
structure HasMultipliers {F : Type} [Field F] (r : ℕ) (𝓜 : LinearCode F Γ.Site) : Prop where
  /-- (a) Around each hub, the functions span few dimensions. -/
  dimOn_le : ∀ v, dimOn 𝓜 (Γ.sites v) ≤ 256 * r ^ 2
  /-- (b) The sites fall into few classes, on each of which the functions take all possible values. -/
  classes : ∃ position : Γ.Site → Fin (Q ^ 4), ∀ X, FreeOn 𝓜 {g | position g = X}
  /-- (c) A walk of two steps rarely returns to a small set of hubs. -/
  contracts : Γ.ContractsSmallSets (5 / r ^ 3)

end SiteGraph
end DualDistance
