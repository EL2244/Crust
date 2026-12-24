import Mathlib
/-!
# Binary search for a counterexample (Lemma 6.9)

An algorithm for xSAT cannot say whether `∀ i < I, Q i` has a counterexample, but it can lead us to
one. The index has `x` bits. Each of the rounds 0, …, x - 1 asks in which half of the remaining range a
counterexample lies, and round `x` asks for the truth value at the index reached. An answer has to be
right only if just one answer is.
-/
namespace SatTimeSpace.BinarySearch

/-- `b` is a right answer in round `r`, if the earlier answers spell the number `pre`. -/
def RightAnswer (x I : ℕ) (Q : ℕ → Prop) (r pre : ℕ) (b : Bool) : Prop :=
  (r < x ∧ ∃ i < I, i / 2 ^ (x - (r + 1)) = 2 * pre + b.toNat ∧ ¬ Q i) ∨
  (¬ r < x ∧ ((b = true ∧ (¬ pre < I ∨ Q pre)) ∨ ((b = false ∧ pre < I) ∧ ¬ Q pre)))

/-- The first `r` answers of an oracle, as a number. -/
def answers (oracle : ℕ → ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | r + 1 => 2 * answers oracle r + (oracle r (answers oracle r)).toNat

theorem answers_lt (oracle : ℕ → ℕ → Bool) (r : ℕ) : answers oracle r < 2 ^ r := by
  induction r with
  | zero => exact Nat.one_pos
  | succ r ih =>
    have := Bool.toNat_le (oracle r (answers oracle r))
    rw [answers, Nat.pow_succ]; omega

/-- **The last answer is the truth value of the universal statement.** -/
theorem search_correct {x I : ℕ} {Q : ℕ → Prop} {oracle : ℕ → ℕ → Bool} (hI : I ≤ 2 ^ x)
    (promise : ∀ r pre, r ≤ x → pre < 2 ^ r → ∀ b, RightAnswer x I Q r pre b →
      ¬ RightAnswer x I Q r pre (!b) → oracle r pre = b) :
    answers oracle (x + 1) % 2 = 1 ↔ ∀ i < I, Q i := by
  -- If some answer is right, then the oracle's is.
  have right (r) (hr : r ≤ x) (b) (some : RightAnswer x I Q r (answers oracle r) b) :
      RightAnswer x I Q r (answers oracle r) (oracle r (answers oracle r)) := by
    have := promise r _ hr (answers_lt oracle r) b some
    generalize oracle r _ = a at *
    cases a <;> cases b <;> first | exact some | simpa using this
  -- So if there is a counterexample, the answers remain a prefix of one.
  have onTrack (fails : ¬ ∀ i < I, Q i) (r) (hr : r ≤ x) :
      ∃ i < I, i / 2 ^ (x - r) = answers oracle r ∧ ¬ Q i := by
    induction r with
    | zero =>
      obtain ⟨i, hi, wrong⟩ : ∃ i < I, ¬ Q i := by simpa using fails
      exact ⟨i, hi, Nat.div_eq_of_lt (hi.trans_le hI), wrong⟩
    | succ r ih =>
      obtain ⟨i, hi, starts, wrong⟩ := ih (by omega)
      rw [show x - r = x - (r + 1) + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul] at starts
      obtain ⟨b, next⟩ : ∃ b : Bool, i / 2 ^ (x - (r + 1)) = 2 * answers oracle r + b.toNat := by
        generalize i / 2 ^ (x - (r + 1)) = longer at starts
        simp only [Bool.exists_bool, Bool.toNat_false, Bool.toNat_true]
        omega
      exact ((right r (by omega) b (.inl ⟨hr, i, hi, next, wrong⟩)).resolve_right fun h => h.1 hr).2
  have last := right x le_rfl
  simp only [RightAnswer, lt_irrefl, false_and, false_or, Bool.forall_bool] at last
  have reached := fun fails => onTrack fails x le_rfl
  simp only [Nat.sub_self, pow_zero, Nat.div_one] at reached
  rw [answers]
  clear right onTrack promise
  cases final : oracle x (answers oracle x) <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> grind

end SatTimeSpace.BinarySearch
