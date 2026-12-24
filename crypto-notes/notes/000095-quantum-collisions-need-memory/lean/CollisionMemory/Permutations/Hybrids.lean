import CollisionMemory.Permutations.RemovePairs
import CollisionMemory.Permutations.FreeValues
import CollisionMemory.Permutations.AddPairs

/-!
# The sequence of hybrids (Section 9.3)

We go from a permutation to a random function in three stages. We add pairs, in geometrically growing batches, until they
cover a constant fraction of the positions. Then we make the values independent, except that each pair still shares one.
Then we take the pairs out again. Here `profile a p (M - p)` is the paper's `a(p)`, and `withFree (unif Y) M a 0` is the
acceptance probability on a random function.
-/

noncomputable section
namespace CollisionMemory
open Finset Real
variable {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] {M T S p : ℕ} {ζ : ℝ} {a : Multiset Y → ℝ}
variable (u : Unnoticed M T S ζ) (card : Fintype.card Y = M) (accepts : AcceptsBag T S M a) (blind : IgnoresLabels a)
include u card accepts blind

/-- Steps 1 and 2. -/
theorem many_pairs_like_random (many : M ≤ 8 * p) (fit : p < M / 2) :
    |profile a p (M - p) - withFree (unif Y) M a 0| ≤ ζ * logb 2 M / 2 := by
  have large := u.large.1
  have independent := free_pairs u card accepts blind many (by omega)
  rw [abs_sub_comm] at independent
  refine (abs_sub_le _ (withPairs (unif Y) a p (M - 2 * p) 0) _).trans ?_
  linarith [remove_pairs u card accepts fit, mul_nonneg u.nonneg (zero_le_four.trans (four_le_logb (M := M) (by omega)))]

/-- Step 3, repeated. Each batch multiplies the number of pairs by at least `6/5`, so four batches double it. -/
theorem few_pairs_like_random (four : 4 ≤ p) (fit : 4 * p ≤ M) :
    |profile a p (M - p) - withFree (unif Y) M a 0| ≤ ζ * logb 2 M * (4 * (logb 2 M - logb 2 p) + 1 / 2) := by
  have cost := mul_nonneg u.nonneg (zero_le_four.trans (four_le_logb (M := M) (by omega)))
  obtain ⟨k, left⟩ : ∃ k, M ≤ p + k := ⟨M, by omega⟩
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
    rcases le_total M (8 * p) with many | few
    · have := logb_le_logb_of_le one_lt_two p0 (Nat.cast_le.2 (by omega : p ≤ M))
      linarith [many_pairs_like_random u card accepts blind many (by omega), mul_le_mul_of_nonneg_left this cost]
    obtain ⟨w, room, batch⟩ : ∃ w, 2 * w + 2 ≤ p ∧ p ≤ 5 * w := ⟨p / 2 - 1, by omega, by omega⟩
    have step := add_pairs u card accepts blind (by omega) room few
    have ratio : 6 / 5 * (p : ℝ) ≤ (p + w : ℕ) := by
      have : (p : ℝ) ≤ 5 * w := by exact_mod_cast batch
      rw [Nat.cast_add]
      linarith
    have grows : logb 2 (2 ^ 1 * (p : ℝ) ^ 4) ≤ logb 2 (((p + w : ℕ) : ℝ) ^ 4) :=
      logb_le_logb_of_le one_lt_two (by positivity) (by linarith [pow_le_pow_left₀ (by positivity) ratio 4, pow_pos p0 4])
    rw [logb_mul (by norm_num) (by positivity), logb_two_two_pow, logb_pow, logb_pow, Nat.cast_one, Nat.cast_ofNat] at grows
    rw [abs_sub_comm] at step
    refine (abs_sub_le _ (profile a (p + w) (M - (p + w))) _).trans ?_
    linarith [ih (p := p + w) (by omega) (by omega) (by omega), mul_le_mul_of_nonneg_left grows cost]

/-- A permutation is like a random function. -/
theorem no_pairs_like_random : |profile a 0 M - withFree (unif Y) M a 0| ≤ 5 * ζ * logb 2 M ^ 2 := by
  have large := u.large.1
  have ζ0 := u.nonneg
  have four := four_le_logb (M := M) (by omega)
  have cost := mul_nonneg ζ0 (zero_le_four.trans four)
  have start : |profile a 0 M - profile a 4 (M - 4)| ≤ 4 * ζ :=
    (dist_le_range_sum_of_dist_le (f := fun p => profile a p (M - p)) (d := fun _ => ζ) 4 fun _ =>
      (abs_sub_comm _ _).trans_le (add_one_pair u card accepts blind (by omega))).trans_eq (by simp)
  have rest := few_pairs_like_random (p := 4) u card accepts blind le_rfl (by omega)
  rw [Nat.cast_ofNat] at rest
  refine (abs_sub_le _ (profile a 4 (M - 4)) _).trans ?_
  linarith [mul_le_mul_of_nonneg_left four ζ0, mul_le_mul_of_nonneg_left four cost,
    mul_nonneg cost (logb_nonneg one_lt_two (by norm_num : (1 : ℝ) ≤ 4))]

/-- A two-to-one function is like a random function. -/
theorem all_pairs_like_random (all : 2 * p = M) : |profile a p p - withFree (unif Y) M a 0| ≤ ζ * logb 2 M := by
  have large := u.large.1
  obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have last := add_one_pair (p := p) u card accepts blind (by omega)
  rw [show M - (p + 1) = p + 1 by omega] at last
  refine (abs_sub_le _ (profile a p (M - p)) _).trans ?_
  linarith [many_pairs_like_random (p := p) u card accepts blind (by omega) (by omega), u.nonneg,
    mul_le_mul_of_nonneg_left (four_le_logb (M := M) (by omega)) u.nonneg]

end CollisionMemory
