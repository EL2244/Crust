import LovaszSchrijver.Induction.Submatrix

/-!
# Choosing the constants (Sections 2.7 and 3.1)

Every loss in the proof is a fixed power of `N = 4ⁿ`, whatever the number and the size of the blocks. So we choose the
number of blocks first, and then make the size of a block a large power of it.
-/

namespace LSLowerBound
open Finset

/-- Among `n K` coordinates there are at most `K ^ l · 4 ^ n` sets of size at most `l`. -/
theorem card_narrow_le {ι : Type} [Fintype ι] {n K : ℕ} (card : Fintype.card ι = n * K) (pos : 0 < K) (l : ℕ) :
    (#(narrow ι l) : ℝ) ≤ K ^ l * 4 ^ n := by
  have K1 : (1 : ℝ) ≤ K := Nat.one_le_cast.2 pos
  rw [← div_le_iff₀' (by positivity)]
  calc _ = ∑ _U ∈ narrow ι l, (1 / K : ℝ) ^ l := by simp [div_eq_mul_inv]
    _ ≤ ∑ U ∈ narrow ι l, (1 / K : ℝ) ^ #U := sum_le_sum fun U hU =>
        pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ K1 (by positivity)) (mem_narrow.1 hU)
    _ ≤ ∑ U : Finset ι, (1 / K : ℝ) ^ #U := sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ = (1 + 1 / K : ℝ) ^ (n * K) := by simpa [card, add_comm] using Fintype.sum_pow_mul_eq_add_pow ι (1 / K : ℝ) 1
    _ ≤ Real.exp 1 ^ n := by rw [pow_mul', one_div]; gcongr; exact Real.one_add_inv_pow_le_exp
    _ ≤ _ := by gcongr; linarith [Real.exp_one_lt_three]

/-- The finest scale is a fixed power of `N`. -/
theorem exists_scales : ∃ c ≤ 169 * 10 ^ 6, ∀ N : ℝ, 100 ≤ N → ∃ M : Scales N, M.tests = N ^ c :=
  ⟨11 * 151 * 65 * 46 * 34, by norm_num, fun N large =>
    ⟨⟨_, _, _, _, _, _, large, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [pow_mul, pow_mul, pow_mul, pow_mul]⟩⟩

/-- Suitable parameters, with `2ᵃ` blocks of `2 ^ (4 (j + 1))` entries and a pseudo-density of degree `2k + r`. -/
theorem exists_parameters (E : Type) [Fintype E] {k r a j : ℕ} (hk : 0 < k) (width : k ≤ Fintype.card E)
    (edges : 4 ≤ Fintype.card E) (sets : a * k ≤ 49999 * Fintype.card E) (blocks : 136 * 10 ^ 7 * Fintype.card E ≤ a * r)
    (error : 17 * 10 ^ 9 * Fintype.card E ≤ j * k) :
    ∃ M : Scales (2 ^ (2 * Fintype.card E)),
      Parameters E (Fin (2 ^ a)) (Fin (2 * 2 ^ j)) k (2 * k + r) (2 ^ (2 * Fintype.card E)) M := by
  obtain ⟨c, hc, scales⟩ := exists_scales
  have two_pow {i j : ℕ} (h : i ≤ j) : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ one_le_two h
  have four : (4 : ℝ) ^ Fintype.card E = 2 ^ (2 * Fintype.card E) := by rw [pow_mul]; norm_num
  have hcn := Nat.mul_le_mul_right (Fintype.card E) hc
  obtain ⟨M, tests⟩ := scales (2 ^ (2 * Fintype.card E)) (le_trans (by norm_num) (two_pow (i := 7) (by omega)))
  refine ⟨M, hk, two_pow (by omega), four.le, ?sets, ⟨r, le_rfl, ?blocks⟩, ?error, ?_⟩
  case sets =>
    refine (card_narrow_le (n := Fintype.card E) (K := 2 ^ a) (by simp) (by positivity) _).trans ?_
    simp only [M.sets_eq, four, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add]
    exact two_pow (by linarith)
  case blocks =>
    simp only [tests, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact two_pow (by linarith)
  case error =>
    simp only [tests, M.sets_eq, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← div_div, div_self two_ne_zero, one_div_pow, mul_one_div, div_pow,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    simp only [← pow_mul, ← pow_add]
    exact two_pow (by linarith [j.zero_le])
  · rw [Fintype.card_fin]
    exact Nat.le_mul_of_pos_right 2 (by positivity)

end LSLowerBound
