import Shared.Complexity.Bits.Binary
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Cryptography.Definitions.Attackers

/-! # Numbers and their strings of digits are converted in polynomial time -/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography

theorem binDigit_eq_cast (x i : ℕ) : binDigit x i = ((x / 2 ^ i : ℕ) : F2) := by
  rw [← ZMod.natCast_mod, ← Nat.toNat_testBit, binDigit]
  cases x.testBit i <;> rfl

variable {α : Type} {e : α → Tree} {n : α → ℕ} {x : ∀ a, Str (n a)}

theorem btime_num (hn : PTime e n) (hx : PTime e x) : BTime e fun a => num (x a) := by
  unfold num
  polytime

theorem ptime_bin {z : α → ℕ} (hn : PTime e n) (hz : BTime e z) : PTime e fun a => bin (n a) (z a) := by
  unfold bin binDigit
  polytime

end PermutablePRP
