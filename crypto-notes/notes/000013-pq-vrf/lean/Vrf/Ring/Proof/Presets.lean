import Vrf.Ring.Statement.Presets
import Vrf.Ring.Proof.OrderShare
import Vrf.Ring.Witness.Code
import Vrf.Ring.Witness.Presets
/-! # The chance of giving up, and the number of leaves -/
noncomputable section
namespace Vrf.Ring
open Classical Fintype Vrf.Vole Finset
theorem stall_le (z : Sizes) {p : ℝ} {e : ℕ} (hz : card z.D = 2 ^ 256) (c : z.counters = 2 ^ 32) (h : (1 - p) ^ z.counters ≤ 1 / 2 ^ e) (q : ℕ) :
    stall z p q ≤ min (q + 1) (2 ^ 256) / 2 ^ e := by
  rw [stall, hz, div_eq_mul_one_div]
  exact mul_le_mul (by push_cast; rfl) h (Even.pow_nonneg (c ▸ ⟨2 ^ 31, by norm_num⟩) _) (by positivity)
theorem Order.size_eq {τ : ℕ} (n : Fin τ → ℕ) : Order.size n = ∑ i, 2 ^ (n i + 1) := by simp [Order.size]
end Vrf.Ring
