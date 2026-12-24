import AdaptiveCoinFlipping.Attack
import AdaptiveCoinFlipping.Value

/-!
# Case 1: if the value is small, dictate tails

We copy the play of the imaginary adversary, and corrupt the speaker whenever it dictates a message. Its expected loss
is small, so heads is unlikely and so is a large penalty.
-/

noncomputable section

namespace AdaptiveCoinFlipping

open Real Protocol

variable {n : ℕ} {M : Type} {ε δ : ℝ}

/-- Some attack has expected loss at most `V`, with one penalty for each player it corrupts. -/
theorem exists_attack_loss_le_value (hε : 0 < ε) (hδ : 0 < δ) (P : Protocol n M) :
    ∃ X : Attack P, ∀ C : Finset (Fin n),
      ((X.run C).ex fun r => exp (δ * r.corrupted.card) * loss ε r.outcome) ≤ exp (δ * C.card) * value ε δ P := by
  induction P with
  | output b => exact ⟨.done b, fun _ => le_rfl⟩
  | message i μ next ih =>
    choose rest ih using ih
    obtain listen | ⟨a, ha, dictate⟩ := value_attained (ε := ε) (δ := δ) i μ next
    · refine ⟨.speak μ subset_rfl rest, fun C => ?_⟩
      rw [listen, ← Law.ex_const_mul, Attack.run, ite_self]
      exact μ.ex_mono fun a => ih a C
    · refine ⟨.corrupt (.pure {i}) (.speak (.pure a) (by simpa using ha) rest), fun C => ?_⟩
      have one_more : ((insert i C).card : ℝ) ≤ C.card + 1 := by exact_mod_cast C.card_insert_le i
      have pos := value_pos (δ := δ) hε (next a)
      calc _ ≤ exp (δ * (insert i C).card) * value ε δ (next a) := by simpa [Attack.run] using ih a (insert i C)
        _ ≤ exp (δ * (C.card + 1)) * value ε δ (next a) := by gcongr
        _ = _ := by rw [dictate, mul_add, mul_one, exp_add, mul_assoc]

/-- **Case 1.** If `V₀ ≤ ε`, then `2 ln(1/ε) / δ` corruptions force tails with probability `1 - 2ε`. -/
theorem canForce_tails [Nonempty M] {P : Protocol n M} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (small : value ε δ P ≤ ε) : P.CanForce (2 * log (1 / ε) / δ) false (1 - 2 * ε) := by
  obtain ⟨X, hX⟩ := exists_attack_loss_le_value hε hδ P
  have expected_loss : ((X.run ∅).ex fun r => exp (δ * r.corrupted.card) * loss ε r.outcome) ≤ ε :=
    (hX ∅).trans (by simpa using small)
  have hℓ : 0 ≤ log (1 / ε) := log_nonneg (one_le_one_div hε hε1)
  refine X.canForce (by positivity) ?heads_is_rare ?penalties_are_few
  case heads_is_rare =>
    refine (Law.pr_le_ex _ (fun r => (mul_pos (exp_pos _) (loss_pos hε _)).le) fun r heads => ?_).trans expected_loss
    rw [loss, ite_eq_left (by simpa using heads), mul_one]
    exact one_le_exp (mul_nonneg hδ.le (Nat.cast_nonneg _))
  case penalties_are_few =>
    have moment : ((X.run ∅).ex fun r => exp (δ * r.corrupted.card)) ≤ exp (log (1 / ε)) := by
      refine le_of_mul_le_mul_right ?_ (pow_pos hε 2)
      rw [← Law.ex_mul_const, exp_log (by positivity), show 1 / ε * ε ^ 2 = ε by field_simp]
      exact (Law.ex_mono _ fun r => mul_le_mul_of_nonneg_left (sq_le_loss hε hε1 _) (exp_pos _).le).trans expected_loss
    exact pr_gt_le_of_ex_exp_le hδ hε moment (two_mul _).ge

end AdaptiveCoinFlipping
