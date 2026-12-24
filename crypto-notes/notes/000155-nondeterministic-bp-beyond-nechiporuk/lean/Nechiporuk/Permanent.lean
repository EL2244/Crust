import Nechiporuk.Permanent.Averaging
import Nechiporuk.Permanent.Circuit

/-!
# The permanent needs Ω(k³) occurrences (Theorem 9.2)

The permanent can evaluate a Boolean circuit (`select`), so a block of O(log k) entries can tell a circuit which minor to
take (`selector_small`, `selector_selects`). Among the products of about k² of these minors, 2^Ω(k² log k) are independent
(`products_independent`). The rank bound gives Ω(k log k) occurrences for the block, wherever in the matrix we put it
(`IsProjection.le_occurrences`).

The steps are those of the paper. The gadgets for Valiant's lemma are different, and are checked by calculating with
elements of square zero. The block is moved by cyclic shifts in place of random permutations.
-/

namespace Nechiporuk

open Filter Real Permanent Detecting

variable {K : Type} [Field K] {k : ℕ}

/-- The bound for any `c` such that the matrix of the circuit fits into a `k × k` matrix. -/
theorem Permanent.le_occurrences (two : (2 : K) ≠ 0) {P : AlgebraicProgram K (Fin k × Fin k)}
    (computes : P.polynomial = (genericMatrix K k).permanent) {c : ℕ} (hc : 1 ≤ c) (room : 1200 * (c * 2 ^ c) ≤ k) :
    k ^ 2 * (0.27 * c * (c * 2 ^ c) - 1 : ℝ) ≤ 2 * (6 * c + 1) * P.occurrences := by
  have large : c ≤ c * 2 ^ c := Nat.le_mul_of_pos_right _ c.two_pow_pos
  have : NeZero k := ⟨by omega⟩
  have inputs := card_input_le c
  -- Step 1: the permanent of the selected submatrix is a projection of the permanent of order `k`.
  have projection : IsProjection (fun y : Input c → Bool => principalPermanent K {i | selector y i}) k := by
    refine select (half := MvPolynomial.C 2⁻¹) ?_ (selector_small hc) _ ?_
    · rw [two_mul, ← map_add, ← two_mul, mul_inv_cancel₀ two, map_one]
    · simp [pow_succ]
      linarith
  -- Step 2: the products for the different tables are independent.
  choose y selects using selector_selects (c := c)
  have independent := products_independent K c
  simp only [← selects] at independent
  -- Step 3: there are (c 2^c)² factors, and each holds `c` bits.
  have bound := projection.le_occurrences computes independent
  have factors : Fintype.card (Shift c × Column c) = (c * 2 ^ c) ^ 2 := by simp; ring
  have tables : Fintype.card (Shift c → Column c → Fin c → Bool) = 2 ^ (c * (c * 2 ^ c) ^ 2) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← pow_mul]
    congr 1
    ring
  have c0 : (0 : ℝ) < c := by exact_mod_cast hc
  rw [factors, tables, edgesNeeded, Nat.cast_pow, Nat.cast_pow, sqrt_sq (Nat.cast_nonneg _), Nat.cast_ofNat,
    logb_two_two_pow] at bound
  refine le_trans (le_of_eq ?_) (bound.trans ?_)
  · push_cast
    field_simp
  · gcongr
    exact_mod_cast inputs

/-- The largest such `c` has `c 2^c = Θ(k)`. -/
private theorem exists_parameter (hk : 9600 ≤ k) : ∃ c, 2 ≤ c ∧ 1200 * (c * 2 ^ c) ≤ k ∧ k ≤ 3600 * (c * 2 ^ c) := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨2, by norm_num⟩
  | succ k _ ih =>
    obtain ⟨c, hc, fits, tight⟩ := ih
    obtain less | rfl := tight.lt_or_eq
    · exact ⟨c, hc, by omega, less⟩
    · have := Nat.mul_le_mul_right (2 ^ c) hc
      have := c.one_le_two_pow
      exact ⟨c + 1, by omega, by rw [pow_succ]; constructor <;> linarith⟩

/-- **Theorem 9.2.** -/
theorem permanent_is_hard : PermanentIsHard := by
  refine ⟨1 / (70 * 3600), by norm_num, (eventually_ge_atTop 9600).mono fun k hk K _ P two computes => ?_⟩
  obtain ⟨c, hc, fits, tight⟩ := exists_parameter hk
  have bound := Permanent.le_occurrences two computes (by omega) fits
  have c2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have tight : (k : ℝ) ≤ 3600 * (c * 2 ^ c) := by exact_mod_cast tight
  have large : (2 : ℝ) * (2 * 2 ^ 2) ≤ c * (c * 2 ^ c) := by gcongr; norm_num
  refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < 14 * c)
  calc _ = k ^ 2 * (0.2 * c * (k / 3600) : ℝ) := by ring
    _ ≤ k ^ 2 * (0.2 * c * (c * 2 ^ c)) := by gcongr; linarith
    _ ≤ k ^ 2 * (0.27 * c * (c * 2 ^ c) - 1) := by gcongr; linarith
    _ ≤ 2 * (6 * c + 1) * P.occurrences := bound
    _ ≤ 14 * c * P.occurrences := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end Nechiporuk
