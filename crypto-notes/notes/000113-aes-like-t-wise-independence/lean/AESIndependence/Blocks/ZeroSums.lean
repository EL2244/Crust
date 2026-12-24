import AESIndependence.Blocks.Binary
import Shared.Algebra.Groups.Alternating
import Shared.Probability.Uniform

/-!
# How often a random set has sum zero

In a space of `q` points, a random set of four has sum zero with probability `1 / (q - 3)`. No other even size does
worse, apart from the empty set and the whole space. This is the count in Step 1 of Lemma 8.9.
-/

noncomputable section
namespace AESIndependence
open Equiv Finset

variable {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]

/-- The probability that the image of `W` under a random even permutation has sum zero. -/
def zeroSum (W : Finset K) : ℝ := (unif (alternatingGroup K)).pr fun g => ∑ y ∈ W, g.1 y = 0

theorem zeroSum_congr {W W' : Finset K} (same : #W = #W') (small : #W + 2 ≤ Fintype.card K) :
    zeroSum W = zeroSum W' := by
  let e := Finset.equivOfCardEq same
  obtain ⟨σ, even, moves⟩ := alternatingGroup.exists_extending_pair (ι := W) (by simpa using small)
    Subtype.val_injective (Subtype.val_injective.comp e.injective)
  rw [zeroSum, ← pr_unif_comp (law_mul_right (⟨σ, even⟩ : alternatingGroup K))]
  refine Law.pr_congr _ fun g => Eq.congr_left ?_
  rw [← sum_coe_sort W, ← sum_coe_sort W']
  exact Fintype.sum_equiv e _ _ fun y => congrArg g.1 (moves y)

variable [Module (ZMod 2) K]

/-- The sum of the image of `W` is the image of exactly one point, which lies in `W` or outside it. -/
theorem zeroSum_recursion (W : Finset K) : ∑ z ∈ W, zeroSum (W.erase z) + ∑ z ∈ Wᶜ, zeroSum (insert z W) = 1 := by
  rw [← (law fun g : alternatingGroup K => g.1.symm (∑ y ∈ W, g.1 y)).sum_pr, ← sum_add_sum_compl W]
  congr 1 <;> refine sum_congr rfl fun z hz => Law.pr_congr _ fun g => ?_
  · show _ ↔ g.1.symm _ = z
    rw [symm_apply_eq, ← add_sum_erase _ _ hz, add_eq_left]
  · show _ ↔ g.1.symm _ = z
    rw [symm_apply_eq, sum_insert (mem_compl.1 hz), Binary.add_eq_zero, eq_comm]

/-- With two more points, the distance from `1 / q` changes its sign and is multiplied by `(j + 1) / (q - j - 1)`. -/
theorem zeroSum_step {W W' : Finset K} (size : #W' = #W + 2) (small : #W' + 2 ≤ Fintype.card K) :
    (#W + 1) * zeroSum W + (Fintype.card K - (#W + 1)) * zeroSum W' = 1 := by
  obtain ⟨M, -, hM⟩ := exists_subset_card_eq (s := W') (n := #W + 1) (by omega)
  have := zeroSum_recursion M
  rwa [sum_congr rfl fun z hz => (zeroSum_congr (W := W) (by rw [card_erase_of_mem hz]; omega) (by omega)).symm,
    sum_congr (s₁ := Mᶜ) rfl fun z hz =>
      (zeroSum_congr (W := W') (by rw [card_insert_of_notMem (mem_compl.1 hz)]; omega) small).symm,
    sum_const, sum_const, card_compl, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega), hM, Nat.cast_succ] at this

theorem zeroSum_pair {W : Finset K} (h : #W = 2) : zeroSum W = 0 := by
  obtain ⟨a, b, ne, rfl⟩ := card_eq_two.1 h
  exact Law.pr_eq_zero _ fun g zero => ne (g.1.injective (Binary.add_eq_zero.1 (by rwa [sum_pair ne] at zero)))

theorem zeroSum_near (n : ℕ) {W : Finset K} (size : #W = 2 * n + 4) (half : 2 * #W ≤ Fintype.card K) :
    (Fintype.card K - 3) * |Fintype.card K * zeroSum W - 1| ≤ 3 := by
  have large : (8 : ℝ) ≤ Fintype.card K := by exact_mod_cast (by omega : 8 ≤ Fintype.card K)
  induction n generalizing W with
  | zero =>
    obtain ⟨M, -, hM⟩ := exists_subset_card_eq (s := W) (n := 2) (by omega)
    have step := zeroSum_step (W := M) (W' := W) (by omega) (by omega)
    rw [zeroSum_pair hM, hM, Nat.cast_ofNat] at step
    rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ Fintype.card K - 3), ← abs_mul,
      show (Fintype.card K - 3) * (Fintype.card K * zeroSum W - 1) = 3 by
        linear_combination (Fintype.card K : ℝ) * step, abs_of_nonneg (by norm_num)]
  | succ n ih =>
    obtain ⟨M, -, hM⟩ := exists_subset_card_eq (s := W) (n := 2 * n + 4) (by omega)
    have step := zeroSum_step (W := M) (W' := W) (by omega) (by omega)
    have room : 2 * (#M + 1 : ℝ) ≤ Fintype.card K := by exact_mod_cast (by omega : 2 * (#M + 1) ≤ Fintype.card K)
    have pos : (0 : ℝ) < #M + 1 := by positivity
    refine (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ pos) (by linarith)).trans (ih hM (by omega))
    calc _ ≤ |Fintype.card K - (#M + 1 : ℝ)| * |Fintype.card K * zeroSum W - 1| :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_abs_self _)) (abs_nonneg _)
      _ = |-((#M + 1) * (Fintype.card K * zeroSum M - 1))| := by
          rw [← abs_mul]; congr 1; linear_combination (Fintype.card K : ℝ) * step
      _ = _ := by rw [abs_neg, abs_mul, abs_of_pos pos]

/-- A random set of a given even size has sum zero with probability at most `1 / (q - 3)`. -/
theorem zeroSum_le (total : ∑ y : K, y = 0) {W : Finset K} (even : 2 ∣ #W) (even' : 2 ∣ #Wᶜ) (inside : W.Nonempty)
    (outside : Wᶜ.Nonempty) : zeroSum W ≤ 1 / (Fintype.card K - 3) := by
  have sizes := card_add_card_compl W
  wlog half : 2 * #W ≤ Fintype.card K generalizing W
  · refine le_of_eq_of_le (Law.pr_congr _ fun g => ?_)
      (this even' (by rwa [compl_compl]) outside (by rwa [compl_compl]) (card_add_card_compl _) (by omega))
    exact Eq.congr_left (Binary.add_eq_zero.1 (by rw [sum_add_sum_compl, Equiv.sum_comp g.1 fun y => y, total]))
  have pos := inside.card_pos
  have large : (4 : ℝ) ≤ Fintype.card K := by exact_mod_cast (by omega : 4 ≤ Fintype.card K)
  rw [le_div_iff₀ (by linarith)]
  by_cases pair : #W = 2
  · simp [zeroSum_pair pair]
  have near := (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
    (zeroSum_near (#W / 2 - 2) (W := W) (by omega) half)
  exact le_of_mul_le_mul_left (a := (Fintype.card K : ℝ)) (by linarith) (by linarith)

end AESIndependence
