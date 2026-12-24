import OTThreshold.Background.Advantage

/-! # Independent outputs are no OT (Lemma 9.4)

If the sender's bits are independent of the receiver's, then he can be right only about a bit that is biased. Either the
other bit is biased too, or his choice favours the more biased one and so can be guessed. -/

namespace OTThreshold
open Complexity

theorem exists_bitSign_mul_eq_abs (x : ℝ) : ∃ b : F2, x * bitSign b = |x| := by
  rcases le_total 0 x with h | h
  · exact ⟨0, by simp [abs_of_nonneg h]⟩
  · exact ⟨1, by simp [abs_of_nonpos h]⟩

/-- **Lemma 9.4.** For independent outputs there are a guess `c'` of the choice `c` and a guess `m' c` of the other bit whose
advantages, together with twice the error, add up to at least 1. -/
theorem exists_guesses (sent : Law Sent) (received : Law Received) : ∃ (c' : F2) (m' : F2 → F2),
    1 ≤ sent.ex fun m => received.ex fun r =>
      bitSign r.1 * bitSign c' + bitSign (m (1 - r.1)) * bitSign (m' r.1) + 2 * if r.2 ≠ m r.1 then 1 else 0 := by
  let bias (i : F2) : ℝ := sent.ex fun m => bitSign (m i)
  have le_one (i : F2) : |bias i| ≤ 1 := sent.abs_ex_le_const fun _ => (abs_bitSign _).le
  choose guess best using exists_bitSign_mul_eq_abs
  refine ⟨guess (received.ex fun r => bitSign r.1), fun c => guess (bias (1 - c)), ?_⟩
  have wrong (a b : F2) : (2 * if a ≠ b then 1 else 0) = 1 - bitSign b * bitSign a := by
    rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;> norm_num
  -- The receiver gains on his own bit at most its bias, which exceeds that of the other bit by `± (|bias 0| - |bias 1|)`.
  have gain : (received.ex fun r => bias r.1 * bitSign r.2) ≤
      received.ex fun r => |bias (1 - r.1)| + bitSign r.1 * (|bias 0| - |bias 1|) := received.ex_mono fun ⟨c, bit⟩ => by
    refine (le_abs_self _).trans ?_
    rcases F2.eq_zero_or_one c with rfl | rfl <;> simp [abs_mul]
  have choice : (received.ex fun r => bitSign r.1) * (|bias 0| - |bias 1|) ≤ |received.ex fun r => bitSign r.1| := by
    refine (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)))
    · linarith [abs_nonneg (bias 0), le_one 1]
    · linarith [abs_nonneg (bias 1), le_one 0]
  rw [Law.ex_add, Law.ex_mul_const] at gain
  rw [Law.ex_comm]
  simp only [wrong, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_mul_const, bias, best] at gain choice ⊢
  linarith

end OTThreshold
