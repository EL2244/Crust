import SixRounds.Birthday.Bounds
import SixRounds.Birthday.Time
import SixRounds.Birthday.Fast
import SixRounds.Birthday.Quasigroups

/-!
# The birthday bounds: ten Feistel rounds and eight Even–Mansour rounds

This is Part III of the paper. One proof serves both constructions, since each is a `Network` (`Instances`). The simulator
(`Simulator`) completes a chain when its length reaches six. Both worlds are compared with a game that uses only independent
uniform words (`Game`). Below, `m` is the number of entries that a round may have: `2 q` for Feistel and `3 q` for Even–Mansour.

**The game is rarely unlucky** (`Risk`).
1. *Few pairs lead to one input.* The pairs of adjacent entries fall on the next round like balls into bins, and it is unlikely
   that any bin gets more than `t` (`State.Random.ex_collisionRisk`). This gives the second term of each bound.
2. *Few chains reach length four.* Of four consecutive entries, the inner two lead to one of the outer two. So there are only
   `O(t m)` long chains (`State.Sparse.ncard_middle`), and the simulator has as few to check (`State.card_checked_le`).
3. *New endpoints miss the long chains,* except with probability `O(t² m² / |W|)` over the whole run (`State.Random.pr_not_lucky`,
   `State.Sparse.spent_le`). This gives the first term.

**While it is lucky, every completion succeeds** (`Forest`).
4. *The chains of length five or more form a forest.* One that is created or extended has an endpoint to itself
   (`State.LuckyMove.regular`), so it closes no cycle (`Network.Regular.forest`).
5. *The cascade stops at length six.* It spreads along a tree, so no chain passes length six while it waits for its turn
   (`Network.Orderly.query`, `Network.Orderly.complete`). That leaves the rounds that a completion needs, and a similar count
   bounds the size of the table (`State.Invariant.count_le`).

**Both worlds follow the game** (`Worlds`, `Comparison`).
6. *The simulator finds every chain of length six,* though it does not see the distinguisher's cipher queries
   (`State.Invariant.exists_due`). Hence the game can match each of its steps (`Setting.Covered.advance`).
7. *A final state is nearly as likely in either world as in the game* (`State.Sound.pr_fits`, `State.AtRest.pr_explains`).

`Setting.convinces` puts these together by induction on the distinguisher, and `Bounds` works out the constants. It remains to
give the simulator a cache and a limit on its queries, to run it in `O(q²)` steps (`Fast`), and on bit strings to turn it into a
program for a Turing machine (`Time`).
-/

noncomputable section
namespace SixRounds
open Cryptography Complexity Birthday

/-! ## In any group -/

theorem ten_rounds_in_any_group : TenRoundsInAnyGroup := fun _ _ _ _ _ q _ three =>
  (Birthday.feistel_convinces three q).indifferentiable

theorem ten_rounds_in_any_quasigroup : TenRoundsInAnyQuasigroup := fun _ _ _ _ _ _ latin q _ three =>
  ((quasiFeistelNetwork_describes latin).convinces_ten rfl three q).indifferentiable

theorem even_mansour_in_any_group : EvenMansourInAnyGroup := fun _ _ _ _ _ _ γ injective q _ three =>
  (Birthday.evenMansour_convinces γ (fun i => Function.invFun (γ i))
    (fun i h h' => Function.leftInverse_invFun (injective i h h')) three q).indifferentiable

/-! ## In `O(q²)` steps -/

theorem ten_rounds_in_quadratic_time : TenRoundsInQuadraticTime :=
  have ⟨M, C, simulates⟩ := feistelFamily.exists_machine 2
  ⟨M, C, fun A q _ three => simulates A (feistel_convinces three q)⟩

theorem even_mansour_in_quadratic_time : EvenMansourInQuadraticTime :=
  have ⟨M, C, simulates⟩ := evenMansourFamily.exists_machine 3
  ⟨M, C, fun A inverse q _ three => simulates ⟨A, inverse⟩ (evenMansour_convinces _ _ inverse three q)⟩

/-! ## On bit strings, in polynomial time -/

theorem ten_rounds_efficiently : TenRoundsEfficiently := by
  obtain ⟨σ, efficient, simulates⟩ := (feistel_runsInPolyTime (m := fun p => 2 * p.q) (by ptime)).exists_program
    (qS := fun p => (12 * p.t + 1) * p.q) (by ptime)
  exact ⟨σ, efficient, fun p three => simulates p (card_str p.n ▸ feistel_convinces three p.q)⟩

theorem ten_rounds_reach_birthday_bound : TenRoundsReachBirthdayBound := by
  obtain ⟨σ, efficient, simulates⟩ := (feistel_runsInPolyTime (m := fun p => 2 * p.q) (by ptime)).exists_program
    (qS := fun p => 10000 * p.n * p.q) (by ptime)
  refine ⟨10000, σ, efficient, fun p hn => simulates p (convinces_of_lt_one (Nat.mul_le_mul_right _ (by omega)) fun small =>
    ⟨feistel_convinces (t := p.n + 2) (by omega) p.q, ?_⟩)⟩
  rw [Nat.cast_ofNat] at small ⊢
  rw [card_str]
  exact bound_le p.q hn (by norm_num) (by norm_num) (by norm_num) small

theorem even_mansour_efficiently : EvenMansourEfficiently := by
  obtain ⟨σ, efficient, simulates⟩ := (evenMansour_runsInPolyTime (m := fun p => 3 * p.q) (by ptime)).exists_program
    (qS := fun p => (18 * p.t + 2) * p.q) (by ptime)
  exact ⟨σ, efficient, fun p three => simulates p (card_str p.n ▸ evenMansour_convinces _ _ _ three p.q)⟩

theorem even_mansour_reaches_birthday_bound : EvenMansourReachesBirthdayBound := by
  obtain ⟨σ, efficient, simulates⟩ := (evenMansour_runsInPolyTime (m := fun p => 3 * p.q) (by ptime)).exists_program
    (qS := fun p => 10000 * p.n * p.q) (by ptime)
  refine ⟨10000, σ, efficient, fun p hn => simulates p (convinces_of_lt_one (Nat.mul_le_mul_right _ (by omega)) fun small =>
    ⟨evenMansour_convinces (t := p.n + 2) _ _ _ (by omega) p.q, ?_⟩)⟩
  rw [Nat.cast_ofNat] at small ⊢
  rw [card_str]
  exact bound_le p.q hn (by norm_num) (by norm_num) (by norm_num) small

/-! ## The choice of `t` -/

theorem choice_of_t : ChoiceOfT := by
  have ceil (x : ℝ) : x ≤ (max 3 ⌈x⌉₊ : ℕ) := (Nat.le_ceil x).trans (by exact_mod_cast le_max_right _ _)
  simp only [ChoiceOfT, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨⟨_, fun N q => logarithmic_t ?_ ?_ ?_ q⟩, fun δ hδ => ⟨_, fun N q => constant_t ?_ ?_ hδ (ceil _)⟩⟩,
    ⟨_, fun N q => logarithmic_t ?_ ?_ ?_ q⟩, fun δ hδ => ⟨_, fun N q => constant_t ?_ ?_ hδ (ceil _)⟩⟩ <;> norm_num

theorem no_larger_power_of_two : NoLargerPowerOfTwo := by
  refine ⟨fun q hq => ?_, fun q t hq three => ?_⟩
  · have : (2 ^ 12 : ℝ) ≤ q := by exact_mod_cast hq
    exact lt_of_lt_of_le (b := 2 ^ 39 * (2 ^ 12) ^ 8 / 2 ^ 128) (by norm_num) (by gcongr)
  · refine lt_of_lt_of_le (b := tenRoundBound (2 ^ 128) (2 ^ 56) t) ?_ (by unfold tenRoundBound; gcongr)
    rcases le_or_gt 7 t with large | small
    · have : (7 : ℝ) ≤ t := by exact_mod_cast large
      refine lt_of_lt_of_le (b := (750 * 7 ^ 2 * (2 ^ 56 : ℕ) ^ 2 / (2 ^ 128 : ℕ) : ℝ)) (by norm_num)
        (le_add_of_le_of_nonneg (by gcongr) (by positivity))
    · interval_cases t <;> norm_num [tenRoundBound, Nat.factorial]

end SixRounds
