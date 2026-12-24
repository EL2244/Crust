import SecretSBoxes.Attacks.Cancelling
import SecretSBoxes.Attacks.Guessing
import SecretSBoxes.Mac.Candidates
import SecretSBoxes.Statements

/-!
# The attacks on CBC-MAC (Section 3.1)

These mark out the range in which the assumption can hold. They also show that the circuits of the model can do what an
attacker would.

The two attacks on random messages have the same shape. Lucky samples link one entry of the table to another, there are
enough of them to connect all the entries, and a circuit follows the links. What remains unknown is guessed, and the
candidates are checked against the samples.
-/

set_option synthInstance.maxSize 4096
namespace SecretSBoxes
open Complexity Filter Finset Mac Attacks

/-- Ask for the tags of the messages `(v, 0, 0, …)` and `(0, a, 0, …)`. They are equal exactly if `a = S v + S 0`. -/
theorem chosen_messages_reveal_the_sbox : ChosenMessagesRevealTheSBox := by
  intro r long
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' long
  obtain ⟨c, bound⟩ : PolyInN fun w => N w * (w * (N w * (2 * w + 5) + 1)) := by poly_in_N
  refine ⟨c, (eventually_ge_atTop 1).mono fun w w_pos => ?_⟩
  let start (a b : Word w) : Message (n + 2) w := Fin.cons a (Fin.cons b 0)
  have place : Word w ⊕ Word w ≃ Fin (2 * N w) := Fintype.equivFinOfCardEq (by simp [two_mul])
  refine ⟨fun i => (place.symm i).elim (start · 0) (start 0 ·),
    fun tags => tabulate fun v a => tags (place (.inl v)) = tags (place (.inr a)), ?_, fun S => ?_⟩
  · exact (tabulate_circuit fun v a => .eq (wires _) (wires _)).mono (by simpa using bound w w_pos)
  · refine congrFun (tabulate_eq fun v a => ?_)
    have cancels : tag S (start v 0) = tag S (start 0 a) ↔ S v + 0 = S 0 + a := chain_cancels S fun _ => rfl
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    rw [cancels, add_zero, ← Word.add_eq_iff, add_comm]

/-- Wait until the chain has cancelled often enough to link all the entries. -/
theorem many_samples_reveal_the_sbox : ManySamplesRevealTheSBox := by
  intro r ρ long many
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' long
  have few := PolyInN.floor_rpow ρ
  obtain ⟨Z, deduction, _⟩ := deduce_from_pairs (n + 2) few
  obtain ⟨k, check⟩ := check_candidates (n + 2)
  obtain ⟨c, bound⟩ : PolyInN fun w => Z w + (⌊(N w : ℝ) ^ ρ⌋₊ + 1) * N w ^ k := by poly_in_N
  refine ⟨c, ?_⟩
  filter_upwards [eventually_ge_atTop 1, coincidences_link_everything (n := n) (by exact_mod_cast many)]
    with w w_pos linked
  obtain ⟨A, size, finds⟩ := check w w_pos _ _ Unit (fun _ => byCancelling) fun _ => deduction w Cancel (0, 0)
  refine ⟨A, size.mono ((one_mul _).trans_le (bound w w_pos)), fun S => (linked S).trans (Law.pr_mono _ fun x h => ?_)⟩
  -- The deduced table is right up to the word `S 0`.
  refine finds _ ⟨(), S 0, ?_⟩
  simp only [byCancelling_eq h, add_add_cancel_right]
  exact ⟨S.bijective, fun _ => rfl⟩

/-- Try every guess at a little fewer than `N ^ s` entries, and let each of them spread. -/
theorem guessing_reveals_the_sbox : GuessingRevealsTheSBox := by
  intro r ρ s long many s_pos s_large
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  have n_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [show ((n + 2 : ℕ) : ℝ) - 2 = n by simp] at s_large
  -- The guessed set has `N ^ s'` words.
  obtain ⟨s', above, below⟩ : ∃ s', max 0 (1 - (ρ - 1) / n) < s' ∧ s' < min s 1 := exists_between <|
    max_lt (lt_min s_pos one_pos) (lt_min s_large (sub_lt_self _ (div_pos (by linarith) n_pos)))
  obtain ⟨⟨s'_pos, s'_large⟩, s'_lt, s'_small⟩ := And.intro (max_lt_iff.1 above) (lt_min_iff.1 below)
  have enough : 1 < ρ + (s' - 1) * n := by linarith [(lt_div_iff₀ n_pos).1 (sub_lt_comm.1 s'_large)]
  have few := PolyInN.floor_rpow ρ
  obtain ⟨Z, deduction, _⟩ := deduce_from_samples (n + 2) few
  obtain ⟨k, check⟩ := check_candidates (n + 2)
  obtain ⟨c, bound⟩ : PolyInN fun w => Z w + (⌊(N w : ℝ) ^ ρ⌋₊ + 1) * N w ^ k := by poly_in_N
  filter_upwards [eventually_ge_atTop 1, chains_link_everything (by linarith) enough, cost_of_guessing c s'_pos s'_lt]
    with w w_pos linked cost
  obtain ⟨G, -, card_G⟩ := exists_subset_card_eq (s := (univ : Finset (Word w))) (n := ⌈(N w : ℝ) ^ s'⌉₊) <| by
    rw [card_univ, card_word, Nat.ceil_le]
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_N w) s'_small.le).trans_eq (Real.rpow_one _)
  obtain ⟨A, size, finds⟩ := check w w_pos _ _ _ (byGuessing G) fun guess => deduction w (Follow G _) (0, guess.1)
  refine ⟨A, size.mono (le_trans (Nat.mul_le_mul ?_ (bound w w_pos)) cost),
    fun S => (linked G S (card_G ▸ Nat.le_ceil _)).trans (Law.pr_mono _ fun x h => ?_)⟩
  · rw [Fintype.card_prod, card_word, Fintype.card_fun, card_word, Fintype.card_coe, card_G]
  -- One of the guesses is right.
  refine finds _ ⟨(S 0, fun v => S v), 0, ?_⟩
  simp only [byGuessing_eq h, add_zero]
  exact ⟨S.bijective, fun _ => rfl⟩

end SecretSBoxes
