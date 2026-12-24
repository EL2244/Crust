import Vrf.Math.Streams.Statement
/-! # A swap exists, and overwriting skips the entries that fail -/
namespace Vrf.Streams

/-- Overwriting the first of two entries is a swap. `refill` keeps the entries that fail the test, and stops when a list ends. -/
def Controls : Prop := (∃ W : Swap (Bool × Bool) Bool, ∀ s a, W.fill s a = (a, s.2)) ∧
  refill (· < 5) [7, 1, 9, 2, 3] [0, 4] = [7, 0, 9, 4, 3] ∧ refill (· < 5) [1] [0, 4] = [0]
theorem controls : Controls := ⟨⟨⟨fun s a => (a, s.2), fun s _ => s.1, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩
end Vrf.Streams
