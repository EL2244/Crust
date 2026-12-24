import ModThree.Digit.Degree
import ModThree.Rank.Wilson

/-! # Adding up the ranks (Section 2.2)

The ranks of the inclusion matrices `W_{j,j+D}` modulo 2 add up to the number of blue inputs.
-/

noncomputable section

namespace ModThree

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n D : ℕ}

theorem digit_eq_of_mem {L : ℤ} (k : ℤ) (low : k * D ≤ L) (high : L < k * D + D) : digit D L = k := by
  rw [← sub_add_cancel L (k * D), digit_add_mul (by omega), digit, Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  simp

theorem exists_stripe (pos : 0 < D) (L : ℤ) : ∃ k : ℤ, k * D ≤ L ∧ L < k * D + D :=
  ⟨L / D, Int.ediv_mul_le L (by omega), by simpa [add_mul] using Int.lt_ediv_add_one_mul_self L (b := D) (by omega)⟩

/-- The stripes to the left of 0 mirror those to the right, with the colours exchanged. -/
theorem digit_mirror (pos : 0 < D) {L L' : ℤ} (h : L + L' = -1) : digit D L = digit D L' + 1 := by
  obtain ⟨k, low, high⟩ := exists_stripe pos L'
  rw [digit_eq_of_mem k low high, digit_eq_of_mem (-(k + 1)) (by linarith) (by linarith)]
  push_cast
  generalize (k : ZMod 2) = k
  revert k
  decide

/-- The colour of a weight is a binary digit of its distance from the first weight of the middle stripe. -/
theorem blue_iff (pos : 0 < D) (w : ℕ) : Blue n D w ↔ digit D (w - (n + 2 - D) / 2) ≠ 0 := by
  have odd (k : ℤ) : (k : ZMod 2) ≠ 0 ↔ Odd k := by simp [ZMod.intCast_eq_zero_iff_even]
  constructor
  · rintro ⟨k, hk, low, high⟩
    rwa [digit_eq_of_mem k (by omega) (by omega), odd]
  · obtain ⟨k, low, high⟩ := exists_stripe pos (w - (n + 2 - D) / 2)
    rw [digit_eq_of_mem k low high, odd]
    exact fun hk => ⟨k, hk, by omega, by omega⟩

/-- For a fixed `t = j - i`, the sum over `j` telescopes. -/
theorem telescope (A : ℕ → Prop) [DecidablePred A] (n m : ℕ) :
    (∑ j ∈ range m, ∑ i ∈ range (j + 1), if A (j - i) then ballotNumber n i else 0) =
      ∑ w ∈ range m, if A (m - 1 - w) then (n.choose w : ℤ) else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ', sum_range_succ', ← add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun w _ => ?_
      simp only [show m - 1 - w = m - (w + 1) by omega, Nat.add_sub_cancel, ballotNumber]
      split_ifs <;> ring
    · simp [ballotNumber]

/-- The first `m` blocks, as far as the middle. By Lucas's theorem, Wilson's condition on `t = j - i` is a digit. -/
theorem sum_rank_first_blocks (hD : D.isPowerOfTwo) {m : ℕ} (le : ∀ j < m, 2 * j + D ≤ Fintype.card ι) :
    ∑ j ∈ range m, (inclusionMatrix ι (ZMod 2) j (j + D)).rank =
      ∑ w ∈ range m, if digit D ((m - 1 - w : ℕ) + D) ≠ 0 then (Fintype.card ι).choose w else 0 := by
  apply Int.natCast_inj.1
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  rw [← telescope fun t => digit D (t + D) ≠ 0]
  refine sum_congr rfl fun j hj => ?_
  rw [wilson (by omega) (by grind)]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨a, rfl⟩ := hD
  rw [show j + 2 ^ a - i = j - i + 2 ^ a by grind, Nat.choose_symm_add, choose_eq_digit, Nat.cast_add]

/-- The ranks add up to the number of blue inputs. The first blocks count those to the left of the middle stripe. Each
of the others is the transpose of one of the first, and they count those to the right. -/
theorem sum_rank_eq_card_blue (hD : D.isPowerOfTwo) :
    ∑ j ∈ range (Fintype.card ι + 1 - D), (inclusionMatrix ι (ZMod 2) j (j + D)).rank =
      Nat.card {x : ι → Bool // Blue (Fintype.card ι) D (weight x)} := by
  classical
  have pos : 0 < D := Nat.pos_of_isPowerOfTwo hD
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter_weight (Blue _ D)]
  simp only [blue_iff pos]
  set n := Fintype.card ι
  have white {L : ℤ} (low : 0 ≤ L) (high : L < D) : ¬digit D L ≠ 0 := by
    simp [digit_eq_of_mem 0 (L := L) (D := D) (by omega) (by omega)]
  rcases Nat.lt_or_ge n D with small | large
  · rw [show n + 1 - D = 0 by omega]
    exact (sum_eq_zero fun w hw => ite_eq_right (white (by omega) (by grind))).symm
  obtain ⟨left, right, total, middle⟩ : ∃ left right : ℕ, n + 1 = left + D + right ∧ (n + 2 - D : ℤ) / 2 = left :=
    ⟨(n + 2 - D) / 2, (n + 1 - D) / 2, by omega, by omega⟩
  rw [show n + 1 - D = left + right by omega, total, middle, sum_range_add, sum_range_add, sum_range_add,
    sum_eq_zero (s := range D) fun w hw => ite_eq_right (white (by omega) (by grind)), add_zero]
  congr 1
  · rw [sum_rank_first_blocks hD (by omega)]
    refine sum_congr rfl fun w hw => ?_
    rw [digit_add_self pos, ← digit_mirror pos (L := w - left) (by grind)]
  · rw [← sum_range_reflect,
      sum_congr rfl fun j hj => rank_inclusionMatrix_compl (j' := j) (k' := j + D) (by grind) (by grind),
      sum_rank_first_blocks hD (by omega), eq_comm, ← sum_range_reflect]
    refine sum_congr rfl fun w hw => ?_
    rw [Nat.choose_symm_of_eq_add (b := w) (by grind)]
    congr 3
    omega

end ModThree
