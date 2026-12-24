import Garbling.Blind.Epoch
import Garbling.Blind.Ends
import Garbling.Blind.Eve
import Garbling.Blind.SmallShapes
import Garbling.Common.Reduction
import Garbling.Statements

/-!
# The attack on the blind oracle (Theorem 5.4)

The blind oracle answers an invalid evaluation with a random string. Invalid evaluations are then one more hash
function, which Eve should learn before she sets off any postponed turn. She cannot, because they look like the valid
ones. So she needs a way of learning that keeps the two views independent even if she leaves it unfinished.

## The steps

Eve's *state* is a public board with a law for each party's view, and the views are independent given the state. The
*weight* of a query is the probability that a party holds it. Each round of the protocol becomes an *epoch*:

    message, decoupling, programming, decoupling, …, decoupling, closing.

* In a **message step** the receiver's weights are so small that Eve can learn about the sender and miss all that the
  receiver holds. But the weights end up larger than they were, by a polynomial factor (`Message/Step`).
* A **decoupling step** undoes this growth. Eve hides the real views in a crowd of decoys, with whose answers she
  overwrites her copy of the table, and can then learn as much as she likes without correlating them
  (`Decoupling/Step`). No circuit may run meanwhile, since it would bypass her copy, so some evaluations stay heavy.
* A **programming step** has the garblers take their postponed turns for these evaluations, in private. From then on
  they are answered like hashes, and the next decoupling step can learn them. The heaviest are *deferred*, and the
  parties are shown to avoid them (`Programming/Step`).
* The **closing step** comes when the parties are unlikely to hold anything that is still heavy (`Epoch`).

## How they are put together

`Wins S budget ε` says that from the state `S` Eve can finish the attack within the budget, with loss `2 ε`, in the real
executions of which the state gives a true account. `Leads S μ price δ` says that she can get from `S` to a state drawn
from `μ` and loses that account with probability at most `δ` (`Tracking`). She wins from any state after the last round,
by sampling a view of Alice (`Ends`), and we work backwards from there, one epoch at a time. So far she may request the
value that an evaluation has on her overwritten copy (`Requests`). `Eve` shows that the real oracle can serve these
requests, if she repeats the attack with fresh decoys and uses `Reveal`.

To read the proof, start with the definitions in `Requests`, `Board`, `World`, `Tracking` and `Potentials`, and go on to
the three `Step` files and `Epoch`. The steps are those of Appendix A. The backward induction replaces its hybrid
execution, some of its rules turn out not to be needed, and the inner exponents differ (`Parameters`).
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting}

/-- With `j` rounds to go, Eve wins at price `j n ^ 814` and with loss `O(j / n²)`. -/
theorem wins_of_ready (t : σ.Tuned) (j : ℕ) {i : ℕ} (left : i + j = σ.n) {S : State σ}
    (ready : S.Ready i (i * σ.n ^ 394) σ.ε₂) : Wins S (j * σ.n ^ 814) (j * (14 * σ.inv 2) + S.Γ / σ.ε₅) := by
  induction j generalizing i S with
  | zero =>
    exact (wins_at_end (ready.round.trans left)).mono (Nat.zero_le _)
      (by simpa using div_nonneg (b := σ.ε₅) S.Γ_nonneg (t.inv_pos 4).le)
  | succ j ih =>
    have small := t.inv_pos 2
    refine (epoch t ready (by omega) ?_ (by positivity) fun S' ready =>
      ih (i := i + 1) (by omega) (by rwa [Nat.succ_mul])).mono (by rw [Nat.succ_mul]; omega) (by push_cast; linarith)
    calc _ = (i + 1) * σ.n ^ 394 := (Nat.succ_mul _ _).symm
      _ ≤ σ.n * σ.n ^ 394 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := (pow_succ' _ _).ge.trans (t.pow_le (394 + 1) 396)

/-- Eve breaks the conversation with loss `30 / n`, by requests that cost as much as `2 n ^ 400` values. -/
theorem brokenByRequests (t : σ.Tuned) (short : ∀ q ∈ smallQueries σ.x, q.length ≤ σ.n)
    (few : (smallQueries σ.x).card ≤ σ.n ^ 815) : σ.BrokenByRequests (2 * σ.n ^ 400 * σ.Λ) (30 / σ.n) := by
  have wins (H : Table) : Wins (σ.initial H) (σ.n * σ.n ^ 814) (14 * σ.inv 1) := by
    refine (wins_of_ready t σ.n (Nat.zero_add _) (S := σ.initial H) ?_).mono le_rfl ?_
    · rw [Nat.zero_mul]; exact ready_initial (t.inv_pos _).le
    · rw [Γ_initial, zero_div]; linarith [t.n_mul_inv 2 1]
  obtain ⟨A, h⟩ := brokenByRequests_of_wins short few wins
  rw [show σ.n ^ 815 + σ.n * σ.n ^ 814 = 2 * σ.n ^ 400 * σ.Λ by rw [t.Λ_eq]; ring] at h
  refine ⟨A, fun T K card => (h T K card).trans ?_⟩
  rw [show (30 : ℝ) / σ.n = 30 * σ.inv 1 by rw [Setting.inv]; ring]
  linarith [t.collision, t.inv_le 900 1]

/-- The real oracle serves these requests at cost `O(n ^ 835)`. -/
theorem serving_cost {n : ℕ} (pos : 0 < n) :
    (n ^ 100) ^ 7 + n ^ 3 * (2 * n ^ 400 * n ^ 415) + n ^ 5 * (2 * n ^ 400) ^ 2 ≤ 7 * n ^ 835 :=
  calc _ = n ^ 700 + 2 * n ^ 818 + 4 * n ^ 805 := by ring
    _ ≤ n ^ 835 + 2 * n ^ 835 + 4 * n ^ 835 := by gcongr <;> omega
    _ = 7 * n ^ 835 := by ring

set_option exponentiation.threshold 1000 in
/-- **Theorem 5.4.** -/
theorem _root_.Garbling.attackOnBlindOracle : AttackOnBlindOracle := by
  obtain ⟨c, serve⟩ := broken_of_requests
  obtain ⟨n₀, large⟩ := Filter.eventually_atTop.1 <|
    (Filter.eventually_ge_atTop (7 * c + 1000)).and (eventually_collisionFree.and (eventually_short.and eventually_few))
  refine allProtocolsBroken_of_conversations ⟨7 * c + 30, n₀, fun F free n le C => ?_⟩
  obtain ⟨large, collision, short, few⟩ := large n le
  have pos : 0 < n := by omega
  let σ : Setting :=
    { n, C, F, free, x := n ^ 100, x_pos := Nat.pow_pos pos, L := (7 * c + 30) * n ^ 835, Λ := n ^ 415 }
  have tuned : σ.Tuned := ⟨show 1000 ≤ n by omega, rfl, by simp only [σ], collision _⟩
  -- Eve wins by making requests, and the real oracle serves them.
  refine (serve σ (2 * n ^ 400) ((7 * c + 30) * n ^ 835) (30 / n) pos (tuned.pow_pos 415) (by positivity)
    (brokenByRequests tuned short few) ?cost le_rfl ?guesses).mono ?loss
  case cost =>
    calc _ ≤ c * (7 * n ^ 835) := Nat.mul_le_mul_left c (serving_cost pos)
      _ = 7 * c * n ^ 835 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  case guesses =>
    calc n * ((7 * c + 30) * n ^ 835) ≤ n * (n * n ^ 835) := by gcongr; omega
      _ = n ^ 837 := by ring
      _ ≤ n ^ (100 * 10) := Nat.pow_le_pow_right pos (by omega)
      _ = _ := pow_mul n 100 10
  case loss =>
    show (30 : ℝ) / n + c / n ≤ _
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 30 + c ≤ 7 * c + 30)) n.cast_nonneg

end Garbling.Blind
