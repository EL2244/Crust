import Standards.Rfc3394.Kernel
import Theorems.Sp80038f

/-! What RFC 3394 asserts of the integrity check. -/
namespace Standards.Rfc3394
open Fips197 (Combination)
open Sp80038f (card_strings card_isSome)
variable {Nk Nr n : ℕ} [Combination Nk Nr]

/-- One in `2^64` of all strings of `n + 1` blocks is accepted. -/
theorem card_unwrap (K : KEK Nk) (IV : Block64) (h) :
    Nat.card {C : Vector Block64 (n + 1) // (unwrap K IV C h).isSome} * 2 ^ 64 = Nat.card (Vector Block64 (n + 1)) := by
  rw [card_isSome (wrap K IV · h) _ (unwrap_eq_some K IV · · h)]
  simp [card_strings, pow_succ]

end Standards.Rfc3394
