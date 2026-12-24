import PlainMinRank.Definitions
import Shared.Cryptography.Efficient
import Shared.Cryptography.Spaces
import Shared.Complexity.PolyTime

/-! # The sizes of the matrices are polynomial -/

namespace PlainMinRank
open Complexity Filter Shared

theorem polyBounded_power (x : ℝ) : PolyBounded fun n => power n x := by
  obtain ⟨c, hc⟩ := exists_nat_ge x
  exact (PolyBounded.id.pow c).of_eventually_le <| (eventually_ge_atTop 1).mono fun n one => Nat.ceil_le.2 <|
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 one) hc).trans_eq (by rw [Real.rpow_natCast, Nat.cast_pow])

/-- A size that is polynomially bounded can be given to a machine as advice. -/
theorem short_advice {f : ℕ → ℕ} (h : PolyBounded f) : PSize enc f := (Cryptography.pbound_of_polyBounded h).size_enc_nat

end PlainMinRank
