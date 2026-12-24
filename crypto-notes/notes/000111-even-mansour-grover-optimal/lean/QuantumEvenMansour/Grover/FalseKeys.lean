import Shared.Probability.Birthday
import Shared.Probability.Part
import QuantumEvenMansour.Reductions.Cipher

/-! # One plaintext and its ciphertext leave at most two keys on average -/

noncomputable section
namespace QuantumEvenMansour.Grover
open Equiv Finset Reduction
open Fintype (card)
open scoped BigOperators
variable {n r : ℕ} {X : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]

theorem pr_lastRound_le (u u' : X) {a a' : X} (ne : a ≠ a') :
    ((unif (Perm X)).pr fun π => π u + a = π u' + a') ≤ 1 / (card X - 1 : ℕ) := by
  by_cases same : u' = u
  · rw [Law.pr_eq_zero _ fun π h => ne (by rwa [same, add_right_inj] at h)]
    positivity
  have big : (0 : ℝ) < (card X - 1 : ℕ) := by
    have := Fintype.one_lt_card_iff.2 ⟨a, a', ne⟩
    exact_mod_cast (by omega : 0 < card X - 1)
  rw [le_div_iff₀ big, Law.pr_eq_sum_fiber _ _ fun π => π u', sum_mul, ← (unif (Perm X)).pr_true,
    Law.pr_eq_sum_fiber _ (fun _ => True) fun π : Perm X => π u']
  refine sum_le_sum fun y _ => ?_
  have fresh := pr_perm_next (S := {()}) (x := fun _ => u') (y := fun _ => y) (fun _ _ _ _ _ => rfl) (a := u)
    (b := y + a' - a) (fun _ _ => same) fun _ _ h => ne (by rwa [eq_sub_iff_add_eq, add_right_inj] at h)
  rw [card_singleton, mul_comm] at fresh
  refine le_trans (mul_le_mul_of_nonneg_right (Law.pr_mono _ ?_) big.le) (fresh.trans_le (Law.pr_mono _ ?_))
  · intro π h
    have value : π u' = y := by tauto
    exact ⟨eq_sub_iff_add_eq.2 (value ▸ by tauto), fun _ _ => value⟩
  · simp

/-- Two keys that differ in the last round key seldom agree on a plaintext. -/
theorem pr_agree_le {k k' : Fin (r + 2) → Block n} (ne : k (Fin.last _) ≠ k' (Fin.last _)) (x : Block n) :
    ((unif (Fin (r + 1) → Perm (Block n))).pr fun P => cipher k P x = cipher k' P x) ≤ 1 / (card (Block n) - 1 : ℕ) := by
  have last (k : Fin (r + 2) → Block n) : cyclicKeys k (r + 1) = k (Fin.last _) :=
    congrArg k (Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_self _)))
  refine (isPart_update (K := fun _ => Perm (Block n)) (Fin.last r)).pr_le fun P => ?_
  simp only [cipher_eq_segment, segment_last, last, Function.update_self,
    Function.update_of_ne (Fin.castSucc_lt_last _).ne]
  exact pr_lastRound_le _ _ ne

theorem expect_agreeing_le {Key : Type} [Fintype Key] [Nonempty Key] {k : Key → Fin (r + 2) → Block n}
    (injective : Function.Injective (k · (Fin.last _))) (K : Key) (x : Block n) :
    𝔼 P : Fin (r + 1) → Perm (Block n), ((unif Key).pr fun K' => cipher (k K') P x = cipher (k K) P x) ≤ 2 / card Key := by
  classical
  have swap : 𝔼 P : Fin (r + 1) → Perm (Block n), ((unif Key).pr fun K' => cipher (k K') P x = cipher (k K) P x) =
      𝔼 K' : Key, (unif (Fin (r + 1) → Perm (Block n))).pr fun P => cipher (k K') P x = cipher (k K) P x := by
    simp only [pr_eq_expect]
    exact expect_comm _ _ _
  rw [swap, Fintype.expect_eq_sum_div_card, ← add_sum_erase _ _ (mem_univ K), ← one_add_one_eq_two (R := ℝ)]
  refine div_le_div_of_nonneg_right (add_le_add (Law.pr_le_one _ _) ?_) (Nat.cast_nonneg _)
  refine (sum_le_sum fun K' other => pr_agree_le (injective.ne (ne_of_mem_erase other)) x).trans ?_
  rw [sum_const, card_erase_of_mem (mem_univ K), nsmul_eq_mul, mul_one_div]
  exact div_le_one_of_le₀ (Nat.cast_le.2 (Nat.sub_le_sub_right (Fintype.card_le_of_injective _ injective) 1))
    (Nat.cast_nonneg _)

end QuantumEvenMansour.Grover
