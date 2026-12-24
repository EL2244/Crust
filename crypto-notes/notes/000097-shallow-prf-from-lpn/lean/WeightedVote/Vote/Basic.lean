import WeightedVote.Definitions.Vote
import Shared.Complexity.Math.F2
import Shared.Probability.RandomLinear
import Shared.Probability.Triangular

/-!
# Votes and tallies

The arithmetic of signs, and the law of the votes at one input.
-/

namespace WeightedVote
open Complexity Cryptography

variable {N R T : ℕ}

@[simp] theorem sign_zero : sign 0 = 1 := rfl

@[simp] theorem sign_one : sign 1 = -1 := rfl

theorem sign_eq_ite : ∀ b : F2, sign b = if b = 0 then 1 else -1 := by decide

theorem sign_add_one : ∀ b : F2, sign (b + 1) = -sign b := by decide

theorem sign_eq_or (b : F2) : sign b = 1 ∨ sign b = -1 := neg_one_pow_eq_or ℤ _

theorem abs_sign (b : F2) : |sign b| = 1 := abs_neg_one_pow _

theorem abs_tally_le (v : Str T) : |tally v| ≤ T := (Finset.abs_sum_le_sum_abs ..).trans (by simp [abs_sign])

/-- Reversing all votes negates the tally. -/
theorem tally_add_one (v : Str T) : tally (v + 1) = -tally v := by simp [tally, sign_add_one]

theorem tally_update (v : Str T) (t : Fin T) (b : F2) : tally (Function.update v t b) = tally v - sign (v t) + sign b := by
  simp [tally, Function.apply_update fun _ => sign, Finset.sum_update_of_mem, add_comm]

/-- At a nonzero input, the votes are independent coins over the choice of the key. -/
theorem law_votes {x : Str N} (nonzero : x ≠ 0) : (law fun (σ : Fin R → Fin T → Str N) r t => x ⬝ᵥ σ r t) = unif _ :=
  law_pi_unif (X := fun _ (s : Fin T → Str N) t => x ⬝ᵥ s t) fun _ =>
    law_pi_unif (X := fun _ s => x ⬝ᵥ s) fun _ => law_dotProduct nonzero

end WeightedVote
