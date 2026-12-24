import SixRounds.Six.Run
import SixRounds.Six.Coincidences
import SixRounds.Six.Size

/-!
# The proof for six rounds

This is Part II of the paper. The simulator is in `Simulator`, and its running time in `Time`. Below, `N` is the number of
words and `M = 306 q²` is the size of the table.

The paper studies tables with variables, and passes to the real world through three games. Here the combinatorics is done in
the real world from the start, with the round functions fixed. A variable stands for one of their values, and what the paper
expresses by linear independence is expressed by *perturbations* of these values that change nothing known (`Hidden`,
`Variables`).

**The equations can be solved.**
1. *Every chain is a valley.* Barring a coincidence, no value is sampled after both its neighbours (`GoodOrder.no_peak`).
2. *Some chain can always wait.* It is the one with the latest value in the two middle rounds
   (`Configuration.some_chain_can_wait`, in `Wait`, which is the file to read first).
3. *The unseen cipher queries leave room.* The chain of such a query is found by a check or keeps a gap of four rounds
   (`Separated.gap`). This stays true after a cipher query (`Invariant.new_chain`) and after a round query
   (`Scene.Finished.invariant`).
4. *The simulator's table reflects the real world* (`Scene.IsAttempt.sound`, `Scene.IsAttempt.finished`). So step 2 applies
   to its equations (`Scene.Finished.canWait`).

**The answers look random.**
5. *The solver outputs a uniformly random solution* (`Triangular.solve_uniform`), and in the real world the variables stand
   for independent random words (`AtMost.reveal_all`). By induction on the distinguisher, the ideal world keeps up with the
   real one (`Safe.run`).

**Three things can go wrong,** each with probability `O(q⁸ / N)`.
6. The values that the distinguisher uses lie in no closed set of `M` points (`table_small`).
7. There is a coincidence among four words of that set (`AtMost.sound`).
8. A check succeeds by luck (`Safe.presume`).
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W] [Module F2 W] [DecidableEq K] [DecidableEq W] [Finite K] [Finite W]

/-- An output that is reached inside a closed set of `M` points is nearly as likely in the ideal world as in the real one. The two
losses are for lucky checks and for coincidences. -/
theorem real_le_ideal {M q : ℕ} {gauss : LinearSystem M → Fin M → F2} (solver : IsSolver gauss)
    (large : 4 * M ^ 4 ≤ Nat.card W ^ 2) {D : Distinguisher K W} (hD : D.AtMost q) (b : Bool) :
    ((randomOracle (Point K W) W).pr fun F => D.run (realWorld F) = b ∧ ∃ S, Confined M D F S) ≤
      (unif (Cipher K W)).ex (success gauss q b q D [] []) + (4 * M ^ 4 + (2 * M + 3) ^ 4) / Nat.card W := by
  have pick (F) : ∃ S : Finset (Point K W), S.card ≤ M ∧ ((∃ S, Confined M D F S) → Confined M D F S) := by
    by_cases h : ∃ S, Confined M D F S
    exacts [h.imp fun _ h => ⟨h.small, fun _ => h⟩, ⟨∅, by simp, (h · |>.elim)⟩]
  choose S small confined using pick
  have start := Safe.run (q := q) (b := b) large solver S hD [] [] ∅ [] []
  refine le_of_le_of_eq (AtMost.sound small (start.mono ?_ le_rfl)) ?_
  · rintro F ⟨output, ex⟩
    obtain ⟨small, closed, covers⟩ := confined F ex
    refine ⟨⟨nofun, output, covers⟩, closed, small, nofun, .nil, nofun, by simp, ?_, fun _ _ => nofun⟩
    simpa [queried, Defined] using Invariant.empty F
  · rw [value_nil, reserve, Finset.card_empty, Nat.sub_zero]
    push_cast
    ring

/-- With `M = 306 q²`, the three losses add up to at most `2³⁹ q⁸ / N`. -/
theorem losses_le {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    (2 ^ 38 * q ^ 8 / N + (4 * (306 * q ^ 2 : ℕ) ^ 4 + (2 * (306 * q ^ 2 : ℕ) + 3) ^ 4) / N : ℝ) ≤ 2 ^ 39 * q ^ 8 / N := by
  have one : (1 : ℝ) ≤ q ^ 2 := one_le_pow₀ (by exact_mod_cast hq)
  have : ((2 * (306 * q ^ 2) + 3) ^ 4 : ℝ) ≤ (615 * q ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  have : (0 : ℝ) ≤ q ^ 8 := by positivity
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ N.cast_nonneg
  push_cast
  linarith

/-- **The simulator for six rounds works** (Theorem 9.3, apart from the running time). -/
theorem convinces (q : ℕ) {gauss : LinearSystem (306 * q ^ 2) → Fin (306 * q ^ 2) → F2} (solver : IsSolver gauss) :
    Convinces (simulator K W gauss q) feistel (randomOracle _ _) (idealCipher K (W × W))
      q (2 * (306 * q ^ 2) ^ 4) (2 ^ 39 * q ^ 8 / Nat.card W) := by
  refine convinces_of_success fun D hD b => ?_
  -- There is little to prove if no query is made, or if the bound exceeds 1.
  have nonneg : 0 ≤ (unif (Cipher K W)).ex (success gauss q b q D [] []) := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain a | _ := D
    · obtain rfl | ne := eq_or_ne a b
      · rw [success_ret (by simp)]; simp
      · simpa [ne] using nonneg
    · exact hD.elim
  rcases le_total (Nat.card W) (2 ^ 39 * q ^ 8) with few | many
  · have : (1 : ℝ) ≤ 2 ^ 39 * q ^ 8 / Nat.card W := (one_le_div (Nat.cast_pos.2 Nat.card_pos)).2 (by exact_mod_cast few)
    exact (sub_nonpos.2 ((Law.pr_le_one _ _).trans this)).trans nonneg
  have large : 4 * (306 * q ^ 2) ^ 4 ≤ Nat.card W ^ 2 := calc
    _ = 4 * 306 ^ 4 * q ^ 8 := by ring
    _ ≤ Nat.card W := by omega
    _ ≤ _ := Nat.le_self_pow two_ne_zero _
  linarith [table_small hq hD, (Law.le_pr_and _ _ _).trans (real_le_ideal solver large hD b), losses_le hq (Nat.card W)]

end SixRounds.Six
