import NoisyXor.Notions
import Shared.Cryptography.ExtraGates.NextBit

/-! # Adding up independent copies

One copy of a generator may be distinguished from uniform with constant advantage. The sum of `ν` copies, each with its own
public value, leaves an advantage of about `2 ^ -ν` times the length. This is Yao's XOR lemma, applied to each next bit. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography

theorem LooksUniformGiven.sum_of_copies {G : GateSet} {X I : Type} [Bits X] [Fintype I] {pub : Law X}
    {out : X → Law (I → F2)} {L L' E N ν : ℕ} (h : LooksUniformGiven G (2 ^ L') (1 / 4) pub out)
    (few : Fintype.card I ≤ 2 ^ N) (many : E + N + 3 ≤ ν) (level : L + 20 * (ν + 1) ≤ L') :
    LooksUniformGiven G (2 ^ L) (1 / 2 ^ E) (pub.iid (Fin ν)) fun w =>
      (Law.pi fun m => out (w m)).map fun y => ∑ m, y m := by
  classical
  have size : 2 ^ (L + 6 * (N + ν + E) + 7) < 2 ^ L' := Nat.pow_lt_pow_right one_lt_two (by omega)
  have first : (joint pub out).map Prod.fst = pub := by simp [joint]
  have one_copy : NextBitsUncorrelated G (2 ^ (L + 6 * (N + ν + E) + 7)) (2 * (1 / 4)) (joint pub out) Prod.fst Prod.snd :=
    IndistWith.nextBits (by rw [first]; exact IndistWith.mono h size le_rfl)
  have sum := one_copy.sum_indistWith (by norm_num) few Nat.lt_two_pow_self.le <| by
    rw [show (2 * (1 / 4) : ℝ) = 1 / 2 by norm_num, one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  rw [first] at sum
  simp only [joint, Law.iid, Law.pi_bind, Law.pi_map] at sum
  exact sum

end NoisyXor
