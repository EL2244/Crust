import OneKey.OnePermutation.Theorem

/-!
# Rotating the key makes its sums hard to guess

A sum of rotations of the key by at most `r` bits is a linear recurrence of order at most `r` on the bits of the key. So its
value and the first `r` bits determine the key.
-/

namespace OneKey
open Finset

variable {n r : ℕ} {S : Finset (Fin (r + 1))}

theorem rotate_apply (i : ℕ) (K : Block n) (j : Fin n) : rotate i K j = K ⟨(j + i) % n, Nat.mod_lt _ j.pos⟩ := by
  refine congrArg K (Fin.ext ?_)
  induction i with
  | zero => exact (Nat.mod_eq_of_lt j.2).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, ih]
    simp [add_assoc]

theorem eq_of_sum_rotate_eq (hS : S.Nonempty) {K K' : Block n} (same : ∑ i ∈ S, rotate i K = ∑ i ∈ S, rotate i K')
    (start : ∀ p : Fin n, p < r → K p = K' p) : K = K' := by
  obtain ⟨top, mem, highest⟩ := S.exists_max_image Fin.val hS
  funext ⟨p, hp⟩
  induction p using Nat.strong_induction_on with
  | _ p earlier =>
    obtain early | late := lt_or_ge p r
    · exact start _ early
    have inside : p - top < n := by omega
    have others (i : Fin (r + 1)) (hi : i ∈ S.erase top) : rotate i K ⟨p - top, inside⟩ = rotate i K' ⟨p - top, inside⟩ := by
      have := highest i (mem_of_mem_erase hi)
      have := Fin.val_ne_of_ne (ne_of_mem_erase hi)
      rw [rotate_apply, rotate_apply]
      exact earlier _ ((Nat.mod_le _ _).trans_lt (by omega : p - top + i < p)) _
    have bit := congrFun same ⟨p - top, inside⟩
    rw [Finset.sum_apply, Finset.sum_apply, ← add_sum_erase S _ mem, ← add_sum_erase S _ mem, sum_congr rfl others] at bit
    simpa only [rotate_apply, show p - top + top = p by omega, Nat.mod_eq_of_lt hp] using add_right_cancel bit

/-- Every nonempty sum of rotated keys takes any value with probability at most `2 ^ r / N`. -/
theorem pr_sum_rotatedKey_le (le : r ≤ n) (hS : S.Nonempty) (a : Block n) :
    ((rotatedKey n r).pr fun k => ∑ i ∈ S, k i = a) ≤ 2 ^ r / 2 ^ n := by
  have few : #{K : Block n | ∑ i ∈ S, rotate i K = a} ≤ #(univ : Finset (Block r)) :=
    card_le_card_of_injOn (fun K p => K (Fin.castLE le p)) (fun _ _ => mem_univ _) fun K hK K' hK' eq =>
      eq_of_sum_rotate_eq hS ((mem_filter.1 hK).2.trans (mem_filter.1 hK').2.symm) fun p hp => congrFun eq ⟨p, hp⟩
  have size (m : ℕ) : Fintype.card (Block m) = 2 ^ m := by simp
  rw [card_univ, size] at few
  rw [rotatedKey, pr_law, pr_unif, size, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast few) (by positivity)

theorem rotated_key_is_secure : RotatedKeyIsSecure := fun r hr => by
  obtain ⟨C, bound⟩ := one_permutation_suffices r hr
  exact ⟨C * 2 ^ r, fun n q lt hq =>
    (bound n q _ _ (by omega) hq fun S a hS => pr_sum_rotatedKey_le lt.le hS.1 a).trans_eq (by ring)⟩

end OneKey
