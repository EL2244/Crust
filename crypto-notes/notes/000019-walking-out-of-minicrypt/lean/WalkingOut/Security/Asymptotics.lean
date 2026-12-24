import WalkingOut.Security
import Shared.Cryptography.Asymptotics

/-!
# The walk at rate 1/2, with `λ = n`

Theorem 8.1 for large `n`. The numbers of runs and moves are polynomial, and `δ` is exponentially small.
-/

namespace WalkingOut
open Complexity Cryptography Filter
open Fintype (card)

variable (F : Type) [Field F] [Fintype F]

/-- `δ ≤ n 2^(-⌊n/2⌋)` is negligible. -/
theorem zeroColumnChance_negligible : Polynomially fun n _ ε => zeroColumnChance F n (n / 2) ≤ ε := by
  have half : ∀ᶠ n in atTop, n ≤ (n / 2) ^ 2 := by
    filter_upwards [eventually_ge_atTop 6] with n large
    nlinarith [show 3 ≤ n / 2 by omega, show n ≤ 3 * (n / 2) by omega]
  refine Level.error_mul (Negligible.inv_two_pow.comp half).polynomially (m := fun n => n) (by fun_prop)
    (.of_forall fun n => (zero_column_is_rare F n (n / 2)).trans ?_)
  rw [mul_one_div]
  gcongr
  · simp
  · exact Nat.ofNat_le_cast.2 Fintype.one_lt_card

/-- **The parties agree,** except with probability `2⁻ⁿ`. -/
theorem walk_is_correct : ∀ᶠ n in atTop, error (walk F n (n / 2) n) ≤ 1 / 2 ^ n := by
  filter_upwards [zeroColumnChance_negligible F 2, eventually_ge_atTop 16] with n rare large
  have : Fact (n / 2 < n) := ⟨by omega⟩
  have square : 16 * (n / 2 + 1) ≤ n ^ 2 := pow_two n ▸ Nat.mul_le_mul large (by omega)
  refine (Security.parties_agree (rare.trans (by gcongr; exact_mod_cast square)) n).trans ?_
  rw [Real.exp_neg, ← one_div, ← Real.exp_one_pow]
  gcongr
  exact Real.exp_one_gt_two.le

/-- **If masks hide, Eve fails.** The reduction loses only a polynomial, in size and in advantage. -/
theorem walk_is_secure [Bits F] [Faithful F] (field : 5 ≤ card F)
    (hide : Polynomially fun n S ε => DCE F n (n / 2) S ε) :
    Polynomially fun n S ε => Secure (walk F n (n / 2) n) S ε := by
  obtain ⟨c, theorem_8_1⟩ := security_under_decision
  -- It runs Eve `a n` times, adds `t n` gates, and loses a factor of `m n`.
  refine (hide.and (zeroColumnChance_negligible F)).of_reduces <| .linear
    (a := fun _ => 1) (t := fun n => (n + card F + len F) ^ c) (m := fun n => numRuns n n * (1 + 4 * numMoves F n))
    (.and (fun _ _ _ _ _ => Indist.mono) (monotonic_le _)) (fun _ _ _ _ _ => Secure.mono)
    (by fun_prop) (by fun_prop) (by unfold numRuns numMoves; fun_prop) ?_
  filter_upwards [eventually_ge_atTop 2] with n large S ε pos ⟨assumption, rare⟩
  have : Fact (n / 2 < n) := ⟨by omega⟩
  obtain ⟨-, -, advantage⟩ := theorem_8_1 F n (n / 2) n field (by omega)
  refine (advantage S ε (by simpa using assumption)).mono le_rfl ?_
  have runs : numRuns (n / 2) n ≤ numRuns n n := by unfold numRuns; gcongr; omega
  calc numRuns (n / 2) n * (zeroColumnChance F n (n / 2) + 4 * numMoves F n * ε)
    _ ≤ numRuns n n * (ε + 4 * numMoves F n * ε) := by grw [rare, runs]
    _ = _ := by push_cast; ring

end WalkingOut
