import ThresholdCircuits.LowerBounds.Patchwork
import ThresholdCircuits.LowerBounds.Newman

/-!
# Finding the size of an entry by binary search

The sizes are divided into ranges of `K` orders of magnitude to the base `W`. After a random shift, most entries avoid
the first order of magnitude of each range. For those entries, a binary search for the range asks only comparisons that
have a gap.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset

variable {n m c K R r : ℕ} {W : ℝ} {P : Fin m → Bits n → Bits n → ℝ}

/-- The size of `t` is in the range number `a`, and not at its start. -/
def InRange (W : ℝ) (K a : ℕ) (t : ℝ) : Prop := W ^ (K * a) * W ≤ |t| ∧ |t| ≤ W ^ (K * (a + 1))

/-- After a suitable scaling, nearly all entries keep clear of the starts of the ranges. -/
theorem exists_shift (hW : 2 ≤ W) (hK : 0 < K) (size : ∀ i x y, 1 ≤ |P i x y| ∧ |P i x y| < 2 ^ 2 ^ c) :
    ∃ (scale : ℝ) (number : Fin m → Bits n → Bits n → ℕ), (∀ i x y, number i x y < 2 ^ c) ∧
      fraction (fun x y => ∃ i, ¬InRange W K (number i x y) (scale * P i x y)) ≤ m / K := by
  have : NeZero K := ⟨hK.ne'⟩
  have one : 1 < W := one_lt_two.trans_le hW
  have pos : 0 < W := one_pos.trans one
  choose level lower upper using fun i x y => exists_nat_pow_near (size i x y).1 one
  obtain ⟨s, -, few⟩ := exists_fraction_le (unif (ZMod K)) (fun s x y => ∃ i, s = -(level i x y : ZMod K))
    fun x y => Law.pr_exists_le_card_mul_const _ fun i => (pr_unif_eq _).le
  refine ⟨W ^ s.val, fun i x y => (s.val + level i x y) / K, fun i x y => ?_,
    le_trans (fraction_mono fun x y => Exists.imp fun i bad => ?_) (few.trans (by simp [div_eq_mul_inv]))⟩
  · have : level i x y < 2 ^ c := (pow_lt_pow_iff_right₀ one_lt_two).1
      (((pow_le_pow_left₀ zero_le_two hW _).trans (lower i x y)).trans_lt (size i x y).2)
    exact Nat.div_lt_of_lt_mul (by nlinarith only [this, ZMod.val_lt s, hK])
  suffices K ∣ s.val + level i x y from
    eq_neg_of_add_eq_zero_left (by simpa using (ZMod.natCast_eq_zero_iff _ _).2 this)
  refine Nat.dvd_of_mod_eq_zero (by_contra fun ne => bad ?_)
  have split := Nat.div_add_mod (s.val + level i x y) K
  have rest := Nat.mod_lt (s.val + level i x y) hK
  dsimp only
  rw [InRange, abs_mul, abs_of_pos (pow_pos pos _), ← pow_succ, mul_add_one]
  exact ⟨le_trans (by rw [← pow_add]; exact pow_le_pow_right₀ one.le (by omega))
      (mul_le_mul_of_nonneg_left (lower i x y) (pow_pos pos _).le),
    (mul_le_mul_of_nonneg_left (upper i x y).le (pow_pos pos _).le).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ one.le (by omega))⟩

/-- What is known of `m` numbers of `c` bits after `j` questions. The numbers are found in turn, from the leading bit
down. -/
def known (c : ℕ) (number : Fin m → Bits n → Bits n → ℕ) (j : ℕ) (x y : Bits n) (i : Fin m) : ℕ :=
  number i x y / 2 ^ (c * i + c - j)

variable {number : Fin m → Bits n → Bits n → ℕ} {Z : Bits n → Bits n → Prop}

theorem known_before (small : ∀ i x y, number i x y < 2 ^ c) {j : ℕ} {i : Fin m} (h : j ≤ c * i) (x y : Bits n) :
    known c number j x y i = 0 :=
  Nat.div_eq_of_lt ((small i x y).trans_le (Nat.pow_le_pow_right two_pos (by omega)))

theorem known_after {j : ℕ} {i : Fin m} (h : c * i + c ≤ j) (x y : Bits n) : known c number j x y i = number i x y := by
  simp [known, Nat.sub_eq_zero_of_le h]

/-- Each step of the search is a comparison with a gap. -/
theorem isQuestion_known (rank : ∀ i, LowRank ℝ (P i) R) (hr : R + 1 ≤ 2 ^ r) (hW : 1 ≤ W)
    (small : ∀ i x y, number i x y < 2 ^ c) (good : ∀ x y, Z x y → ∀ i, InRange W K (number i x y) (P i x y)) (D : ℕ)
    {j : ℕ} (hj : j < c * m) : IsQuestion Z (known c number j) (known c number (j + 1)) (r * 2 * D + 1) (W⁻¹ ^ D) := by
  intro v
  obtain ⟨i, d, begun, left⟩ : ∃ (i : Fin m) (d : ℕ), c * i ≤ j ∧ c * i + c = j + 1 + d := by
    have := Nat.div_add_mod j c
    have := Nat.mod_lt j (Nat.pos_of_ne_zero (n := c) (by rintro rfl; simp at hj))
    exact ⟨⟨j / c, Nat.div_lt_of_lt_mul hj⟩, c - 1 - j % c, by dsimp only; omega⟩
  have pos := one_pos.trans_le hW
  refine ⟨fun x y => number i x y < (2 * v i + 1) * 2 ^ d,
    fun yes => Function.update v i (2 * v i + if yes then 0 else 1), ?_,
    isNearRatio_compare (rank i) hr (pow_pos pos (K * ((2 * v i + 1) * 2 ^ d))) pos (fun x y h => ?_) D⟩
  · rintro x y rfl
    funext i'
    dsimp only
    obtain lt | rfl | lt := lt_trichotomy i' i
    · have : c * i' + c ≤ c * i := Nat.mul_le_mul_left c (Nat.succ_le_of_lt lt)
      rw [Function.update_of_ne lt.ne, known_after (by omega), known_after (by omega)]
    · simp only [Function.update_self, known, show c * i' + c - j = d + 1 by omega,
        show c * i' + c - (j + 1) = d by omega, decide_eq_true_eq, ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d),
        pow_succ, ← Nat.div_div_eq_div_mul]
      split_ifs <;> omega
    · have : c * i + c ≤ c * i' := Nat.mul_le_mul_left c (Nat.succ_le_of_lt lt)
      rw [Function.update_of_ne lt.ne', known_before small (by omega), known_before small (by omega)]
  obtain ⟨lower, upper⟩ := good x y h.1 i
  simp only [decide_eq_true_eq]
  split_ifs with yes
  · exact upper.trans (pow_le_pow_right₀ hW (Nat.mul_le_mul_left K yes))
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hW (Nat.mul_le_mul_left K (not_lt.1 yes))) pos.le).trans lower

/-- When the search has ended, the entries can be scaled so that Newman's approximation applies. -/
theorem isNearRatio_known (rank : ∀ i, LowRank ℝ (P i) R) (hr : R + 1 ≤ 2 ^ r) {w : ℕ} {scale : ℝ}
    {vote : (Fin m → Bool) → ℝ} (bounded : ∀ σ, |vote σ| ≤ 1) {φ : Bits n → Bits n → ℝ}
    (good : ∀ x y, Z x y → φ x y = vote (fun i => 0 < P i x y) ∧
      ∀ i, InRange (2 ^ w) K (number i x y) (scale * P i x y))
    (d : ℕ) (v : Fin m → ℕ) : IsNearRatio (fun x y => Z x y ∧ known c number (c * m) x y = v) φ
      (m + r * 2 * (w * K + 1) * d * m) (2 * m * (1 / 2) ^ d) := by
  refine isNearRatio_signs (fun i => (rank i).const_mul (|scale| / (2 ^ w) ^ (K * v i))) hr bounded ?_ d
  rintro x y ⟨hZ, rfl⟩
  obtain ⟨eq, range⟩ := good x y hZ
  have found (i : Fin m) := known_after (number := number) (Nat.mul_le_mul_left c (Nat.succ_le_of_lt i.2)) x y
  simp only [found]
  refine ⟨eq.trans (congrArg vote (funext fun i => decide_eq_decide.2 ?_)), fun i => ?_⟩
  · have : scale ≠ 0 := left_ne_zero_of_mul (abs_pos.1 (lt_of_lt_of_le (by positivity) (range i).1))
    exact (mul_pos_iff_of_pos_left (div_pos (abs_pos.2 this) (by positivity))).symm
  rw [abs_mul, abs_of_nonneg (a := _ / _) (by positivity), div_mul_eq_mul_div, ← abs_mul, one_le_div (by positivity),
    div_le_iff₀ (by positivity)]
  exact ⟨(le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)).trans (range i).1,
    (range i).2.trans_eq (by ring)⟩

end ThresholdCircuits.LowerBounds
