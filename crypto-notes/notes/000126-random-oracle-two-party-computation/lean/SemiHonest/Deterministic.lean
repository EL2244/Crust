import SemiHonest.Deterministic.Asymptotics

/-!
# The oracle never helps with a deterministic function (Section 8)

The parties play twenty questions about their inputs, and the given protocol only suggests questions that are safe to answer.

1. `Learner/` has the learner of Barak and Mahmoody. Its two consequences are in `CutAndPaste` and `ChangingInput`. They are all
   that the rest of the proof knows about the protocol (`exists_rehearsable`).
2. `Rehearsal/` turns these facts into one balanced and private cut of the table (`exists_step`).
3. `Repetition` and `Removal` repeat the cut (`exists_public_coin`) and do away with the public coins (`removable_common`).
4. `Kernel` reduces two different outputs to one (`removable_different`).
-/

namespace SemiHonest
open Deterministic

theorem Deterministic.Removable.words {C n : ℕ} {OA OB : Type} {dom} {fA : Word n → Word n → OA} {fB : Word n → Word n → OB}
    (removable : Fits (Word n) (Word n) n → Removable C n dom fA fB) : OracleRemovable (C + 70004) dom fA fB := by
  intro P k δ hn hk pos lt R K few correct privacy
  have card : Nat.card (Word n) ≤ 2 ^ n := by simp
  obtain ⟨one, base⟩ := le_base hn P.messages_pos pos lt
  have log : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div pos).2 lt.le)
  obtain ⟨j, low, high⟩ : ∃ j : ℕ, 2 * Real.log (1 / δ) ≤ j ∧ j < 2 * Real.log (1 / δ) + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  have fine : 1 ≤ δ * 2 ^ j := by
    rw [← div_le_iff₀' pos, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    nlinarith [Real.log_two_gt_d9]
  obtain ⟨Q, no, correct, privacy, sends⟩ :=
    removable ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩, hn, card, card⟩ P k j δ K pos lt fine
      (pow_le_pow_right₀ (by linarith) (by omega)) ⟨hk, few, correct, privacy⟩
  refine ⟨Q, no, correct, privacy, sends.mono ?_⟩
  have size : (1 : ℝ) ≤ n * P.messages ^ 2 := by exact_mod_cast Nat.mul_le_mul hn (Nat.pow_pos (n := 2) P.messages_pos)
  simp only [R]
  push_cast
  linarith [mul_nonneg (Nat.cast_nonneg C) (add_nonneg (zero_le_one.trans size) log)]

theorem common_output : CommonOutput :=
  let ⟨_, h⟩ := removable_common; ⟨_, fun _ _ dom f => Removable.words (h dom f)⟩

theorem different_outputs : DifferentOutputs :=
  let ⟨_, h⟩ := removable_different; ⟨_, fun _ _ _ fA fB => Removable.words (h fA fB)⟩

theorem deterministic_asymptotically : DeterministicAsymptotically := fun _ _ hX hY => by
  obtain ⟨n, hn, fits⟩ := exists_fits hX hY
  obtain ⟨_, common⟩ := removable_common
  obtain ⟨_, different⟩ := removable_different
  exact ⟨fun _ dom f => asymptotically_of_removable hn fits fun κ => common (dom κ) (f κ) (fits κ),
    fun _ _ fA fB => asymptotically_of_removable hn fits fun κ => different (fA κ) (fB κ) (fits κ)⟩

theorem never_if_deterministic : NeverIfDeterministic := by
  rintro X Y OA OB fA fB hX hY ⟨P, performs⟩
  obtain ⟨Q, c, δ, poly, small, h⟩ := (deterministic_asymptotically X Y hX hY).2 OA OB fA fB P (.of_performs performs)
  choose no sends correct privacy using h
  exact ⟨Q, δ, poly.mono fun κ => Nat.cast_le.1 (sends κ).2, small,
    fun κ => ⟨no κ, by simpa using (privacy κ).toSecure (correct κ)⟩⟩

end SemiHonest
