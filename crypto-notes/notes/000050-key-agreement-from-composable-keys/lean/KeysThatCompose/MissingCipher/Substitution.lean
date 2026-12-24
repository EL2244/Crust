import KeysThatCompose.MissingCipher.Classical
import KeysThatCompose.Statements.MissingCipher

/-!
# A linear number of plaintexts is necessary (Section 4)

In the substitution cipher the blocks are single letters. Known plaintexts for `n / 2` random letters cover well under
half of the alphabet, and they say next to nothing about the encryption of any other letter.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography Finset

namespace Substitution
variable {n t : ℕ}

/-- The encryption of a letter that has not been seen is equally likely to be that of any other such letter. -/
theorem pr_guess_le (guess : (Fin t → Fin n) → Fin n) (seen : Fin t → Fin n) {y : Fin n} (fresh : ∀ i, seen i ≠ y) :
    (n - t : ℕ) * ((unif (Key n)).pr fun g => guess (fun i => g (seen i)) = g y) ≤ 1 := by
  have alike {z : Fin n} (hz : z ∈ (univ.image seen)ᶜ) :
      ((unif (Key n)).pr fun g => guess (fun i => g (seen i)) = g z) =
        (unif (Key n)).pr fun g => guess (fun i => g (seen i)) = g y := by
    simp only [mem_compl, mem_image, mem_univ, true_and, not_exists] at hz
    rw [← pr_unif_comp (law_mul_right (Equiv.swap y z))]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (fresh _) (hz _)]
  have many : n - t ≤ #(univ.image seen)ᶜ := by
    rw [card_compl, Fintype.card_fin]
    exact Nat.sub_le_sub_left (card_image_le.trans (by simp)) n
  calc _ ≤ ∑ z ∈ (univ.image seen)ᶜ, (unif (Key n)).pr fun g => guess (fun i => g (seen i)) = g z := by
        rw [sum_congr rfl fun _ => alike, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 many) (Law.pr_nonneg ..)
    _ ≤ 1 := by
      rw [← Law.ex_card_filter]
      exact Law.ex_le_const _ fun g => Nat.cast_le_one.2 <|
        card_le_one.2 fun _ hz _ hz' => g.injective ((mem_filter.1 hz).2.symm.trans (mem_filter.1 hz').2)

/-- A given letter is more likely than not to be missing from the known plaintexts. -/
theorem pr_fresh (large : 100 ≤ n) (few : 2 * t ≤ n) [NeZero n] (y : Fin n) :
    0.54 ≤ ((unif (Fin n)).iid (Fin t)).pr fun seen => ∀ i, seen i ≠ y := by
  have hundred : (100 : ℝ) ≤ n := by exact_mod_cast large
  have small : (1 / n : ℝ) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have quarter : ((n / 4 + 1 : ℕ) : ℝ) * (1 / n) ≤ 0.26 := by
    have : (100 * (n / 4 + 1 : ℕ) : ℝ) ≤ 26 * n := by exact_mod_cast (by omega : 100 * (n / 4 + 1) ≤ 26 * n)
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith
  have bernoulli := one_add_mul_le_pow (a := -(1 / n : ℝ)) (by linarith) (n / 4 + 1)
  rw [Law.pr_iid_forall _ (· ≠ y), Law.pr_not, pr_unif_eq, Fintype.card_fin, Fintype.card_fin]
  calc (0.54 : ℝ) ≤ 0.74 ^ 2 := by norm_num
    _ ≤ ((1 + -(1 / n)) ^ (n / 4 + 1)) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    _ ≤ (1 - 1 / n) ^ t := by
      rw [← pow_mul, ← sub_eq_add_neg]
      exact pow_le_pow_of_le_one (by linarith) (sub_le_self _ (by positivity)) (by omega)

/-- However the letters are written as blocks, no attacker succeeds half of the time. -/
theorem recoveryRate_lt {X : Type} [MulAction (Key n) X] [NeZero n] (large : 100 ≤ n) (few : 2 * t ≤ n)
    {letter : Fin n → X} (distinct : Function.Injective letter)
    (substitutes : ∀ (g : Key n) y, g • letter y = letter (g y)) (A : (Fin t → X × X) → Key n) :
    recoveryRate (law letter) A < 1 / 2 := by
  have rate : recoveryRate (law letter) A = (unif (Fin n)).ex fun y => ((unif (Fin n)).iid (Fin t)).ex fun seen =>
      (unif (Key n)).pr fun g => A (fun i => (letter (seen i), letter (g (seen i)))) y = g y := by
    simp only [recoveryRate, knownPairs, law, Law.map_map, Law.iid, Law.pi_map, Law.pr_eq, Law.ex_map, Law.pr_map,
      substitutes, distinct.eq_iff]
    rw [Law.ex_comm, Law.ex_congr _ fun _ => Law.ex_comm .., Law.ex_comm]
  refine rate.trans_lt (lt_of_le_of_lt (Law.ex_le_const _ fun y => ?_) (by norm_num : (0.49 : ℝ) < 1 / 2))
  refine (Law.ex_le_add_pr _ (bad := fun seen => ¬∀ i, seen i ≠ y) (c := 1 / 50) (by norm_num)
    (fun _ => Law.pr_le_one ..) fun seen fresh => ?_).trans ?_
  · rw [le_div_iff₀' (by norm_num)]
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 50 ≤ n - t)) (Law.pr_nonneg ..))
      (pr_guess_le (fun images => A (fun i => (letter (seen i), letter (images i))) y) seen (not_not.1 fresh))
  · rw [Law.pr_not]
    linarith [pr_fresh large few y]

end Substitution

open Substitution in
theorem half_as_many_plaintexts_as_letters : HalfAsManyPlaintextsAsLetters := by
  refine ⟨substitution, fun n => .pure (letter n 0), isEfficient_substitution,
    samplable_iff.2 (.pure (show PTime enc fun n (i : Fin n) => if i.val = 0 then (1 : F2) else 0 by ptime)), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 100] with n large S A _
  have : NeZero n := ⟨by omega⟩
  have uniform : randomEncryption (Key n) (letter n 0) = law fun y : Fin n => letter n y :=
    (law_congr fun g => smul_letter g ⟨0, by omega⟩).trans (law_comp (law_perm_apply _) fun y : Fin n => letter n y)
  show recoveryRate (randomEncryption (Key n) (letter n 0)) A < 1 / 2
  rw [uniform]
  exact recoveryRate_lt large (by omega) letter_injective smul_letter A

end KeysThatCompose
