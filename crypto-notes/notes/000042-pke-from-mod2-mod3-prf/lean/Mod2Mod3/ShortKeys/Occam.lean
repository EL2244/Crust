import Mod2Mod3.Prediction.Basic
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Uniform

/-! # Occam's razor

A key that often disagrees with the true one is very unlikely to agree with it on many examples. There are only 2^n keys, so
with high probability none of them does. -/

namespace Mod2Mod3
open Complexity Cryptography

/-- **Occam's razor.** Any key of n bits that is consistent with l(n + l) examples predicts with error at most 2/l. -/
theorem error_of_consistent {X Coins : Type} [Finite Coins] [Nonempty Coins] {n l : ℕ} {F : Str n → X → F2} {k : Str n}
    (input : Coins → X) (l_pos : 0 < l) {find : (Fin (l * (n + l)) → X × F2) → Str n}
    (consistent : ∀ x i, F (find (examplesAt (F k) x)) (x i) = F k (x i)) :
    error (fun z => F (find z.1) z.2) (F k) input ≤ 2 / l := by
  let distance (k' : Str n) : ℝ := (unif Coins).pr fun c => ¬F k' (input c) = F k (input c)
  let Misleading (k' : Str n) (c : Fin (l * (n + l)) → Coins) : Prop :=
    1 / l ≤ distance k' ∧ ∀ i, F k' (input (c i)) = F k (input (c i))
  have halves : (1 - 1 / l : ℝ) ^ l ≤ 1 / 2 :=
    (Real.one_sub_pow_le_inv (by positivity) (by simp [Nat.cast_inv_le_one]) l).trans_eq (by field_simp; norm_num)
  have rare (k') : (unif _).pr (Misleading k') ≤ (1 / 2) ^ (n + l) := by
    by_cases far : 1 / l ≤ distance k'
    · have agree : ((unif Coins).pr fun c => F k' (input c) = F k (input c)) ≤ 1 - 1 / l :=
        le_sub_comm.1 (far.trans_eq (Law.pr_not _ _))
      refine (Law.pr_mono _ fun _ => And.right).trans ?_
      rw [pr_unif_forall fun c => F k' (input c) = F k (input c), Fintype.card_fin, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (Law.pr_nonneg ..) _) ((pow_le_pow_left₀ (Law.pr_nonneg ..) agree l).trans halves) _
    · exact (Law.pr_eq_zero _ fun _ misleading => far misleading.1).trans_le (by positivity)
  have all_rare : ((unif _).pr fun c => ∃ k', Misleading k' c) ≤ 1 / l := calc
    _ ≤ Fintype.card (Str n) * (1 / 2 : ℝ) ^ (n + l) := Law.pr_exists_le_card_mul_const _ rare
    _ = 1 / 2 ^ l := by simp [pow_add]
    _ ≤ _ := by gcongr; exact_mod_cast Nat.lt_two_pow_self.le
  rw [error, pr_unif_prod, show (2 : ℝ) / l = 1 / l + 1 / l by ring]
  refine le_trans (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun c honest => ?_) (add_le_add le_rfl all_rare)
  exact le_of_not_ge fun far => honest ⟨_, far, consistent fun i => input (c i)⟩

end Mod2Mod3
