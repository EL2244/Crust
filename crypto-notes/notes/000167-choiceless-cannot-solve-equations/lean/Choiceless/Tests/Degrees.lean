import Choiceless.Tests.Programming.Numbers
/-! The out-degree of a vertex, as a program computes it. -/
namespace Choiceless.Tests
open Finset HF
open FirstOrder.Language (adj)
open scoped Classical
noncomputable section

def degree (𝔄 : FinStructure .graph) (x : HF 𝔄.Elem) : ℕ := #{y ∈ atoms 𝔄 | Related 𝔄 adj ![x, y]}

theorem degree_atom (𝔄 : FinStructure .graph) (x : 𝔄.Elem) : degree 𝔄 (atom x) = {y | 𝔄.rel adj ![x, y]}.ncard := by
  rw [degree, atoms, filter_image, card_image_of_injective _ atom_injective, ← Set.ncard_coe_finset]
  simp only [coe_filter_univ, related_pair]

end
end Choiceless.Tests
