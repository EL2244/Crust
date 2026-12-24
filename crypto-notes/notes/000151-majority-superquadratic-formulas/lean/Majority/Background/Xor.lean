import Majority.Background.FormulaSize

/-!
# The XOR of many functions

A balanced tree of XORs on N functions uses each of them O(N) times.
-/

namespace Majority.IsMeasure
open Finset

variable {ι κ : Type} {μ : BoolFn ι → ℝ} {g : κ → BoolFn ι} {k : ℝ}

/-- The XOR of at most 2^d functions of measure at most `k`. -/
theorem parity_le_pow (hμ : IsMeasure μ) (hk : 0 ≤ k) {d : ℕ} {S : Finset κ} (hS : #S ≤ 2 ^ d) (hg : ∀ j ∈ S, μ (g j) ≤ k) :
    μ (fun x => parity S fun j => g j x) ≤ 4 ^ d * k := by
  classical
  induction d generalizing S with
  | zero =>
    obtain rfl | ⟨j, hj⟩ := S.eq_empty_or_nonempty
    · simpa [hμ.const] using hk
    · obtain rfl : {j} = S := eq_of_subset_of_card_le (singleton_subset_iff.2 hj) hS
      simpa using hg j hj
  | succ d ih =>
    obtain ⟨T, sub, half⟩ := exists_subset_card_eq (Nat.div_le_self #S 2)
    have rest := card_sdiff_add_card_eq_card sub
    have left := ih (S := T) (by omega) fun j hj => hg j (sub hj)
    have right := ih (S := S \ T) (by omega) fun j hj => hg j (mem_sdiff.1 hj).1
    rw [← union_sdiff_of_subset sub]
    simp only [parity_union disjoint_sdiff]
    refine (hμ.xor_le _ _).trans ?_
    rw [pow_succ]
    linarith

/-- The XOR of N functions of measure at most `k` has measure at most 4 N² k. -/
theorem parity_le (hμ : IsMeasure μ) (hk : 0 ≤ k) {S : Finset κ} (hg : ∀ j ∈ S, μ (g j) ≤ k) :
    μ (fun x => parity S fun j => g j x) ≤ 4 * #S ^ 2 * k := by
  obtain rfl | ne := S.eq_empty_or_nonempty
  · simp [hμ.const]
  refine (hμ.parity_le_pow hk Nat.lt_log2_self.le hg).trans (mul_le_mul_of_nonneg_right ?_ hk)
  have le : (2 : ℝ) ^ (#S).log2 ≤ #S := by exact_mod_cast Nat.log2_self_le ne.card_pos.ne'
  calc (4 : ℝ) ^ ((#S).log2 + 1) = 4 * (2 ^ (#S).log2) ^ 2 := by rw [pow_right_comm, pow_succ']; norm_num
    _ ≤ _ := by gcongr

end Majority.IsMeasure
