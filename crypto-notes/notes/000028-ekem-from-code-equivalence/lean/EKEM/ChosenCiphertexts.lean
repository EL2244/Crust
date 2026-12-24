import EKEM.ChosenCiphertexts.RealPads
import EKEM.ChosenCiphertexts.UnrelatedPads

/-! # From an attack to four codes (Section 13)

An attacker gives a `test` for four codes that sometimes accepts them with their real pads, but almost never with
unrelated pads.

* `advantage_le_honest` (Steps 1 to 4): the game can be played without secret keys, and the attacker gains an advantage
  only by putting the message of a challenge into a query, where it can be caught.
* `honest_le_test` (Step 5): with the real pads, the test catches it as often as the honest game does.
* `test_hybrid_two` (Step 5): with unrelated pads the messages are hidden, so the test almost never does. -/

noncomputable section
namespace EKEM

variable {A : Program Query} {U T Q q m : ℕ}

theorem advantage_le_one (steps : A.CostsAtMost (fun _ => 1) T) (asks : A.CostsAtMost queries Q) :
    eKEM.advantage A U ≤ 1 := by
  have mem (b) : eKEM.acceptance A U b ∈ Set.Icc (0 : ℝ) 1 := by
    rw [acceptance_eq]
    exact ex_mem_unit _ fun _ => ex_mem_unit _ fun _ => ex_mem_unit _ fun _ => acceptanceGiven_mem steps asks ..
  exact abs_le.2 ⟨by linarith [(mem true).1, (mem false).2], by linarith [(mem true).2, (mem false).1]⟩

set_option exponentiation.threshold 1000 in
/-- If the test accepts the real pads with probability at most `p`, whichever key it embeds them in, then the attacker
has little advantage. -/
theorem advantage_le (hU : U ≤ 2 ^ 32) (steps : A.CostsAtMost (fun _ => 1) T) (asks : A.CostsAtMost queries Q)
    (superposed : A.CostsAtMost superposedQueries q) (hm : 1 ≤ m) {p : ℝ} (hp : 1 / 2 ^ 400 ≤ p)
    (rare : ∀ i : Fin U, ((hybrid 0).bind (test A T m i)).pr (· = true) ≤ p) :
    eKEM.advantage A U ≤ U * p + 2 * √(q * U * p / m) + Q / 2 ^ 166 + 1 / 2 ^ 190 := by
  have pos : 0 < p := lt_of_lt_of_le (by positivity) hp
  -- The error of the embedding is a tiny multiple of `p`.
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 + 1 / 2 ^ 400 := ⟨_, rfl⟩
  have c_pos : 0 < c := by rw [hc]; positivity
  have main : eKEM.advantage A U - Q / 2 ^ 166 - 3 / 2 ^ 192 - U * (c ^ 2 * p) ≤ 2 * √(q * (U * (c ^ 2 * p) / m)) := by
    refine le_two_mul_sqrt q.cast_nonneg (by positivity) fun l hl => ?_
    have sum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin U) _ =>
      (honest_le_test (T := T) (m := m) i hU asks).trans (show _ ≤ c ^ 2 * p by rw [hc]; linarith [rare i])
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
    have := (advantage_le_honest hU steps asks superposed hm hl).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left sum (by positivity)))
    rw [add_mul, one_div_mul_eq_div, ← div_div] at this
    linarith
  rw [show q * (U * (c ^ 2 * p) / m) = c ^ 2 * (q * U * p / m) by ring, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq c_pos.le, hc] at main
  linarith [advantage_le_one (U := U) steps asks, Real.sqrt_nonneg (q * U * p / m), mul_nonneg U.cast_nonneg pos.le,
    Q.cast_nonneg (α := ℝ)]

end EKEM
