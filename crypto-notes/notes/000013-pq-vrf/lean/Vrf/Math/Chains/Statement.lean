import Mathlib.Order.Antichain
import Mathlib.Data.Finset.Card
/-! # Width of an order -/
namespace Vrf.Math.Chains

/-- No antichain has more than W members. -/
def WidthLe (α : Type) [LE α] (W : ℕ) : Prop := ∀ A : Finset α, IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ W
end Vrf.Math.Chains
