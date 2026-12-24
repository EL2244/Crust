import SparseSearchToDecision.Recovery.WholeKey

/-!
# General predicates: recovering the key (Section 8)

A statistic that depends on the key leads to the key in three steps.

1. `hasSensitiveTest_of_statistic` (Proposition 8.2). On a key of `2 n` bits, the statistic gives a test that reacts to
   one bit, for a noticeable fraction of the keys.
2. `HasSensitiveTest.listsOutside` (Lemma 8.4). Trying the test on random selections from a region of a longer key reads
   all the bits outside that region, for almost all keys.
3. `listsKey_of_two_regions` or `listsKey_of_copies`. Two disjoint regions give the whole key. If positions may repeat,
   then four copies of a short key can stand in for a long one.

Each step reuses its samples in all its runs, so the samples grow only by a factor `O(d² log n)`.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Finset

namespace Recovery
variable {n N k M d s T : ℕ}

/-- The number of samples that the steps need together. Each passage to a subinstance costs a factor `16 * 8 ^ k`, and
the test, whose gap is `1 / (6 d)`, is run on `24 (6 d)² log n` batches. -/
def samplesNeeded (k n M d : ℕ) : ℕ := 16 * 8 ^ k * (24 * (6 * d) ^ 2 * Nat.log 2 n * (16 * 8 ^ k * M))

theorem le_samplesNeeded (two : 2 ≤ n) (d_pos : 0 < d) : 16 * 8 ^ k * M ≤ samplesNeeded k n M d := by
  have log_pos := Nat.log_pos one_lt_two two
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by positivity))

/-- The three steps, when `T` bounds all the other parameters. -/
theorem listsKey_of_bounded_statistic [NeZero n] [NeZero N] {model : Positions} {P : Predicate k}
    (statistic : HasStatistic model P n M d s T) (longer : LongerKey model n N) (two : 2 ≤ n) (large : 2 * k ^ 2 ≤ n)
    (d_pos : 0 < d) (n_le : n ≤ M) (d_le : 2 ^ d ≤ T) (N_le : 8 * n ≤ T) (samples_le : samplesNeeded k n M d ≤ T)
    (T_le : T ^ 2000 ≤ 2 ^ n) :
    ListsKey model P N (samplesNeeded k n M d) ((s + 1) * T ^ (24 * k + 4000)) (T ^ (24 * k + 4000)) (1 - 1 / n) := by
  have T_two : 2 ≤ T := by omega
  have M_pos : 0 < M := by omega
  have truncation_harmless : 512 * T ≤ 2 ^ M := le_trans (by pow_bound) (T_le.trans (Nat.pow_le_pow_right two_pos n_le))
  have test := hasSensitiveTest_of_statistic statistic large d_pos le_rfl d_le (by omega)
    ((le_samplesNeeded two d_pos).trans samples_le) truncation_harmless
  have outside {N : ℕ} [NeZero N] (dense : N ≤ 8 * n) (U : Fin (3 * n) ↪ Fin N) :=
    test.listsOutside (M' := samplesNeeded k n M d) U two large dense (by positivity) (by omega) le_rfl (by pow_bound)
      (by pow_bound) (le_trans (by pow_bound) T_le)
  obtain ⟨long, dense⟩ | ⟨rfl, rfl⟩ := longer
  · exact (listsKey_of_two_regions long (by pow_bound) (le_trans (b := T) (by omega) (by pow_bound))
      (outside dense)).mono le_rfl (by pow_bound) (by pow_bound)
  · exact (listsKey_of_copies (le_trans (b := T) (by omega) (by pow_bound)) (by pow_bound)
      (outside (by omega) (firstThree N))).mono le_rfl (by pow_bound) (by pow_bound)

end Recovery

open Recovery in
/-- **A statistic that depends on the key gives a list that contains the key.** Here `T` stands for the paper's
`n ^ O(L)`. -/
theorem listsKey_of_statistic (k : ℕ) : ∃ C : ℕ,
    ∀ (model : Positions) (P : Predicate k) (n N M M' d s T : ℕ) [NeZero n] [NeZero N],
      HasStatistic model P n M d s T → 0 < d → 2 ^ d ≤ T → n ≤ M → M ≤ T → T ^ C ≤ 2 ^ n →
      LongerKey model n N → C * M * d ^ 2 * Nat.log 2 n ≤ M' →
      ListsKey model P N M' ((s + 1) * T ^ C) (T ^ C) (1 - 1 / n) := by
  obtain ⟨C, C_large, C_samples, C_exponent⟩ : ∃ C, 2 * k ^ 2 + 2 ≤ C ∧ 864 * (16 * 8 ^ k) ^ 2 ≤ C ∧
      (16 * k + 80) * (24 * k + 4000) ≤ C :=
    ⟨_, le_max_left _ (max _ _), le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
  refine ⟨C, fun model P n N M M' d s T _ _ statistic d_pos d_le n_le M_le T_le longer enough => ?_⟩
  have d_lt : d < T := d.lt_two_pow_self.trans_le d_le
  have two : 2 ≤ T := by omega
  have large : C ≤ n := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left two C).trans T_le)
  have n_le_T : n ≤ T := n_le.trans M_le
  -- A fixed power of `T` bounds all the parameters.
  have samples_le : samplesNeeded k n M d ≤ T ^ (16 * k + 80) := by
    have d_le_T := d_lt.le
    have log_le := (Nat.log_le_self 2 n).trans n_le_T
    unfold samplesNeeded
    pow_bound
  have power_le {j : ℕ} (le : j ≤ 24 * k + 4000) : (T ^ (16 * k + 80)) ^ j ≤ T ^ C := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) ((Nat.mul_le_mul_left _ le).trans C_exponent)
  have samples : samplesNeeded k n M d ≤ M' :=
    calc _ = 864 * (16 * 8 ^ k) ^ 2 * M * d ^ 2 * Nat.log 2 n := by rw [samplesNeeded]; ring
      _ ≤ C * M * d ^ 2 * Nat.log 2 n := by gcongr
      _ ≤ M' := enough
  have lists := listsKey_of_bounded_statistic (statistic.mono le_rfl le_rfl (by omega) (by pow_bound)) longer (by omega)
    (by omega) d_pos n_le (by pow_bound) (by pow_bound) samples_le ((power_le (by omega)).trans T_le)
  exact lists.mono samples (Nat.mul_le_mul_left _ (power_le le_rfl)) (power_le le_rfl)

end SparseSearchToDecision
