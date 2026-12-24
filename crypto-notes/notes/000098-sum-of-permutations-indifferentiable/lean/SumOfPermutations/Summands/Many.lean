import SumOfPermutations.Summands.OneMore
import Shared.LinearAlgebra.Logb

/-!
# Any number of further summands

We add one summand at a time. Each sampler starts with one more unit of credit than the one before, so together they run
out with probability less than `1 / N`.
-/

noncomputable section
namespace SumOfPermutations

/-- The memory `M`, with `j` samplers. -/
def WithSamplers (M G : Type) : ℕ → Type
  | 0 => M
  | j + 1 => WithSamplers M G j × Sampler G

namespace Procedure
variable {G M : Type} [AddGroup G] [Fintype G] {ℓ q : ℕ} {c ε : ℝ}

/-- The simulator for `j` more summands. -/
def more (S : Procedure G G (Fin ℓ × Bool × G) G M) : (j : ℕ) → Procedure G G (Fin (ℓ + j) × Bool × G) G (WithSamplers M G j)
  | 0 => S
  | j + 1 => (S.more j).oneMore (Nat.log 2 (Fintype.card G) + j)

variable {S : Procedure G G (Fin ℓ × Bool × G) G M} (large : 1 ≤ Real.logb 2 (Fintype.card G)) (hc : 0 ≤ c)
include large hc

theorem IsFast.more (fast : S.IsFast (Real.logb 2 (Fintype.card G)) c) (j : ℕ) :
    (S.more j).IsFast (Real.logb 2 (Fintype.card G)) (c + j * (j + 9) / 2) := by
  induction j with
  | zero => rwa [show c + (0 : ℕ) * ((0 : ℕ) + 9) / 2 = c by norm_num]
  | succ j ih =>
    rw [show c + (j + 1 : ℕ) * ((j + 1 : ℕ) + 9) / 2 = c + j * (j + 9) / 2 + (j + 1) + 4 by push_cast; ring]
    refine ih.oneMore _ (by linarith) (by positivity) (by positivity) ?_
    push_cast
    linarith [Real.natLog_two_le_logb (Fintype.card G), mul_le_mul_of_nonneg_left large j.cast_nonneg]

theorem Simulates.more (h : S.Simulates (sumOfMany G ℓ) q ε) (fast : S.IsFast (Real.logb 2 (Fintype.card G)) c)
    (room : Real.logb 2 (Fintype.card G) + 2 * q ≤ Fintype.card G / 3) (j : ℕ) :
    (S.more j).Simulates (sumOfMany G (ℓ + j)) q (ε + 1 / Fintype.card G) := by
  have geometric : (S.more j).Simulates (sumOfMany G (ℓ + j)) q
      (ε + (1 / 2) ^ (Nat.log 2 (Fintype.card G) + 1) - (1 / 2) ^ (Nat.log 2 (Fintype.card G) + j + 1)) := by
    induction j with
    | zero => exact fun D hD => (h D hD).trans_eq (by ring)
    | succ j ih => exact fun D hD => (ih.oneMore _ (fast.more large hc j) room D hD).trans_eq (by ring)
  refine fun D hD => (geometric D hD).trans ((sub_le_self _ (by positivity)).trans (add_le_add le_rfl ?_))
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (Nat.cast_pos.2 Fintype.card_pos)
    (by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card G)).le)

end Procedure
end SumOfPermutations
