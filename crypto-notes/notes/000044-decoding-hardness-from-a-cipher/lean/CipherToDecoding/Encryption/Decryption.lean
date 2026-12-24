import Mathlib
import CipherToDecoding.Statements
import Shared.Cryptography.Noise.FixedWeight
import Shared.Probability.RandomLinear

/-!
# Alekhnovich's scheme decrypts

The secret noise `e` is orthogonal to the dual of the public key. So an encryption of 0 decrypts to the inner product of
two sparse vectors, which seldom have a position in common.
-/

namespace CipherToDecoding
open Complexity Cryptography Matrix

namespace Alekhnovich
variable {N w : ℕ}

/-- By symmetry, each position of a uniform string of weight `w` is 1 with probability `w / N`. -/
theorem pr_fixedWeight_apply (le : w ≤ N) (i : Fin N) : (fixedWeight N w).pr (· i ≠ 0) = w / N := by
  have same (j) : (fixedWeight N w).pr (· j ≠ 0) = (fixedWeight N w).pr (· i ≠ 0) := by
    conv_rhs => rw [← fixedWeight_map_perm le (Equiv.swap i j)]
    simp only [Law.pr_map, Function.comp_apply, Equiv.swap_apply_left]
  have total : ∑ j, (fixedWeight N w).pr (· j ≠ 0) = w := by
    simp only [Law.pr_eq, ← Law.ex_sum]
    refine (Law.ex_congr_support _ fun e he => ?_).trans (Law.ex_const _ _)
    rw [← (mem_support_fixedWeight le).1 he, hammingNorm_eq_sum]
    simp
  simp only [same, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  rw [← total, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 i.pos.ne')]

theorem pr_fixedWeight_dotProduct (le : w ≤ N) (e : Str N) :
    (fixedWeight N w).pr (e ⬝ᵥ · ≠ 0) ≤ hammingNorm e * (w / N) := by
  refine le_trans (Law.pr_mono _ fun e' odd => ?_)
    (Law.pr_exists_mem_le_card_mul _ {i | e i ≠ 0} fun i _ => (pr_fixedWeight_apply le i).le)
  obtain ⟨i, -, common⟩ := Finset.exists_ne_zero_of_sum_ne_zero odd
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, left_ne_zero_of_mul common⟩, right_ne_zero_of_mul common⟩

end Alekhnovich

theorem alekhnovich_decrypts : AlekhnovichDecrypts := by
  intro n w pos le E keys generated
  obtain ⟨A, -, generated⟩ := Law.mem_support_bind.1 generated
  obtain ⟨x, -, generated⟩ := Law.mem_support_bind.1 generated
  obtain ⟨e, weight, rfl⟩ := Law.mem_support_map.1 generated
  rw [mem_support_fixedWeight le] at weight
  simp only [E, Encryption.error, alekhnovichScheme, ite_true, one_ne_zero, ite_false, Ne, Option.some_inj]
  constructor
  · rw [Law.pr_bind]
    refine Law.ex_le_const_support _ fun y dual => ?_
    obtain ⟨-, code, word⟩ := (Law.mem_support_cond (Law.pr_pos_iff.2 ⟨0, by simp, by simp⟩)).1 dual
    rw [dotProduct_add, dotProduct_mulVec, code, zero_dotProduct, zero_add, dotProduct_comm] at word
    simpa only [Law.pr_map, dotProduct_add, word, zero_add, weight, sq, mul_div_assoc, Nat.cast_mul, Nat.cast_ofNat]
      using Alekhnovich.pr_fixedWeight_dotProduct le e
  · have nonzero : e ≠ 0 := hammingNorm_pos_iff.1 (weight ▸ pos)
    rw [pr_unif_comp (law_dotProduct (F := F2) nonzero) (¬· = 1), Law.pr_not, pr_unif_eq]
    norm_num

end CipherToDecoding
