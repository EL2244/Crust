import Vrf.Hash.Walk.Proof.Numbers
import Vrf.Hash.Walk.Proof.Odds
/-! Pins of the process, and a number of tables that is too small. -/
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Finset Quantum.Textbook
open scoped ENNReal
/-- One chosen index lets its two copies pass. A blind index lets all three pass. With no proof nothing passes. -/
theorem pin_G : G (t := 2) ![0, 0, 0] ![1] = 2 ∧ G (t := 2) ![0, 0, 0] ![0] = 3 ∧ G (t := 2) ![0, 0, 0] ![] = 0 ∧
    G (t := 3) ![0, 0, 1, 1, 1] ![2, 0] = 3 ∧ G (t := 3) ![0, 0, 1, 1, 1] ![0, 2] = 4 := by decide +kernel
variable {t : ℕ} [NeZero t]
/-- One query passes k tables exactly when each index is among Q blind ones. -/
theorem survives_one (Q k : ℕ) : survives t Q k 1 = (1 - (1 - 1 / t) ^ Q) ^ k := one_query Q k
theorem survives_zero (Q k : ℕ) : survives t Q k 0 = 0 := by rw [survives, pr_mean]; exact congrArg ENNReal.toReal (sv_zero t Q k)
/-- All m trials of chance Q/t succeed with chance (Q/t)^m. -/
theorem pin_trials {Q : ℕ} (h : Q ≤ t) (m : ℕ) : trials t m (fun _ => Q) m = (Q / t) ^ m := by
  have : tr t m (fun _ => Q) m = (Q / t) ^ m := by
    induction m with
    | zero => simp [tr, ind]
    | succ m ih =>
      have z : tr t m (fun _ => Q) (m + 1) = 0 := (mean_ind_eq_zero _ _).2 fun u _ k => by
        have := card_le_univ ({n | (u n : ℕ) < Q} : Finset (Fin m)); simp only [Fintype.card_fin] at this k; omega
      have := mean_two (low t Q) 0 (tr t m (fun _ => Q) m)
      rw [card_low, min_eq_right h, zero_add, zero_add] at this
      rw [tr_succ, pow_succ, ← ih, ← this]
      refine congrArg _ (funext fun v => ?_); by_cases e : (v : ℕ) < Q <;> simp [low, e, z]
  rw [trials_eq, this]; simp
theorem above_target {e k : ℕ} (h : ((2 ^ e) ^ 2 ^ 10) ^ k < ((2 ^ e) ^ 2 ^ 10 - (2 ^ e - 1) ^ 2 ^ 10) ^ k * 2 ^ 128) :
    ¬ survives (2 ^ e) (2 ^ 10) k 1 ≤ (1 : ℕ) / 2 ^ 128 := by
  have e1 := scaled 1 (2 ^ e) (2 ^ 10) (by positivity) Nat.one_le_two_pow
  have e2 := scaled ((2 ^ e - 1) ^ 2 ^ 10) ((2 ^ e) ^ 2 ^ 10) k (by positivity) (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  rw [Nat.cast_one] at e1
  rw [survives_one, e1, e2, not_le, div_lt_div_iff₀ (by positivity) (by positivity), Nat.cast_one, one_mul]
  exact_mod_cast h
/-- **Fewer tables fail:** the bound of `Numbers` is false at 12 tables of 2^20 and at 31 tables of 2^14. -/
theorem few_tables : (¬ ∀ q : ℕ, survives (2 ^ 20) (2 ^ 10) 12 q ≤ q / 2 ^ 128) ∧
    ¬ ∀ q : ℕ, survives (2 ^ 14) (2 ^ 10) 31 q ≤ q / 2 ^ 128 :=
  ⟨fun h => above_target (by decide +kernel) (h 1), fun h => above_target (by decide +kernel) (h 1)⟩
end Vrf.Hash.Walk
