import DecodingToLWE.ShortLists.Iteration
import DecodingToLWE.Translation.LPN
import DecodingToLWE.Translation.SubsetSum

/-! # From long lists to short lists (Section 10)

Long lists would make the dimension of LWE too large. Rather than shorten the lists, we add rows.

1. `low_rank_noise` (Lemma 10.2): under LPN, a combination of few public matrices plus noise of low rank looks uniform.
2. `Disguise.pseudorandom` (Corollary 10.3): with long lists, those matrices can be uniform and the combination sparse.
3. `Selector.pseudorandom` (Lemma 10.5): such sums disguise the lists of a pad as uniform lists.
4. `more_rows` (Lemma 10.6): a subset sum with disguised pads as its errors is a subset sum with more rows.
5. `exists_hardAt_short`: after a constant number of these rounds the lists are short, compared with the number of rows.

Their files are `LowRankNoise`, `Disguises`, `Selectors`, `OneRound` and `Iteration`. -/

namespace DecodingToLWE
open Filter MoreRows

/-- **Proposition 10.1**, against programs. Every large `u` lies between `z ^ N` and `z ^ (N + 1)` for some `z`, and Lemma 7.1
adjusts the sizes. -/
theorem short_lists_for_programs [Subroutines] {C : ℕ} (lpn : AllRatesLPNForPrograms) (binary : BinaryListsForPrograms)
    (long : LongListsForPrograms C) : ShortListsForPrograms := fun e a => by
  obtain ⟨N, ω, excess, pos, few, short, hard⟩ := exists_hardAt_short lpn binary long e
  refine eventually_atTop.1 ((Large.base pos ((hard ((N + 1) * (a + 1) * 20)).and (eventually_ge_atTop 2))).mono ?_)
  rintro u ⟨z, ⟨hard, z2⟩, below, -, above⟩ J w b _ hQ many length size
  obtain rfl | J₀ := eq_or_ne J 0
  · exact subsetSumMod_zero_hard
  have : NeZero z := ⟨by omega⟩
  have u2 : 2 ≤ u := le_trans (by poly) below
  have e₀ : e ≠ 0 := by rintro rfl; rw [pow_zero] at many; omega
  -- The given problem has fewer rows than the hard one, and more and longer lists.
  have more : z ^ ω ≤ w := (Nat.pow_le_pow_iff_left e₀).1 (le_trans (by poly) (below.trans many))
  have longer : z ^ (N + excess) ≤ b := (Nat.pow_le_pow_iff_left e₀).1 <| le_trans
    (by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by linarith))
    ((Nat.pow_le_pow_left below _).trans length)
  -- All its sizes are at most a power `K` of `z`.
  have up {x : ℕ} (h : x ≤ u ^ (a + 1)) : x ≤ (z ^ (N + 1)) ^ (a + 1) := h.trans (Nat.pow_le_pow_left above.le _)
  rw [pow_mul, pow_mul] at hard
  generalize (z ^ (N + 1)) ^ (a + 1) = K at hard up
  have hw : w ≤ u ^ a := (Nat.le_mul_of_pos_right _ (Nat.pos_of_neZero b)).trans size
  have hb : b ≤ u ^ a := (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by positivity) more)).trans size
  obtain ⟨two, hu, level, hQ, hw, hb⟩ : 2 ≤ K ∧ u ≤ K ∧ u ^ a ≤ K ∧ 2 ^ J ≤ K ∧ w ≤ K ∧ b ≤ K := by
    and_intros <;> exact up (by poly)
  exact (hard J J₀ (by poly)).subsetSum_mono (by simpa using above.le) (by simpa using more) (by simpa using longer)
    (by positivity) (by poly)

/-- **Proposition 10.1.** All-Rates-LPN, Binary-Lists and Long-Lists, with any exponent `C`, imply Short-Lists. -/
theorem short_lists {𝒜 : Attackers} {C : ℕ} (lpn : AllRatesLPN 𝒜) (binary : BinaryLists 𝒜) (long : LongLists 𝒜 C) :
    ShortLists 𝒜 :=
  letI := 𝒜.subroutines
  ShortLists.ofPrograms (short_lists_for_programs lpn.forPrograms binary.forPrograms long.forPrograms)

end DecodingToLWE
