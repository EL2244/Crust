import AffineExtractors.Election.Construction
import AffineExtractors.Formula

/-!
# The sizes fit

The inequalities between the parameters that the analysis uses. Its small probabilities are written as powers of
`η = 2 ^ (-m/8)`.
-/

noncomputable section

namespace AffineExtractors.Election

/-- The hypotheses of Theorem 9.1, for inputs of `n` bits. -/
structure Fits (E : Election) (n : ℕ) : Prop where
  large : 6000 ≤ E.χ
  many_candidates : n ^ 6 ≤ 2 ^ E.χ
  power_of_two : ∃ l, E.L = 2 ^ l
  large_bins : 8 * E.χ ≤ E.L
  dimension : E.m ^ 28 ≤ n

def η (E : Election) : ℝ := 2⁻¹ ^ (E.L * E.χ)

variable {E : Election} {n : ℕ}

theorem η_pos (E : Election) : 0 < E.η := pow_pos (by norm_num) _

theorem two_pow_mul_η_pow (E : Election) (i j : ℕ) : 2 ^ (E.L * E.χ * i) * E.η ^ (i + j) = E.η ^ j := by
  rw [pow_add, ← mul_assoc, pow_mul, ← mul_pow, η, ← mul_pow]
  norm_num

/-- The shortened strings have `m²⁶` bits. -/
theorem length_eq (E : Election) : 8 * E.L * (E.e * E.χ) = E.m ^ 26 := by
  rw [mul_left_comm, ← m, e, ← pow_succ]

namespace Fits

variable (fits : E.Fits n)
include fits

theorem χ_pos : 0 < E.χ := lt_of_lt_of_le (by norm_num) fits.large

theorem le_L : 48000 ≤ E.L := by linarith [fits.large, fits.large_bins]

theorem mul_χ_le : 384000 * E.χ ≤ E.m := Nat.mul_le_mul_right _ (by linarith [fits.le_L])

theorem le_m : 2 ^ 31 ≤ E.m := by linarith [fits.large, fits.mul_χ_le]

theorem m_pos : 0 < E.m := lt_of_lt_of_le (by norm_num) fits.le_m

/-- A further factor `m` outweighs every constant that occurs. -/
theorem absorb (c i j : ℕ) (hc : c ≤ 2 ^ 31 := by norm_num) (lt : i < j := by norm_num) : c * E.m ^ i ≤ E.m ^ j :=
  (Nat.mul_le_mul_right _ (hc.trans fits.le_m)).trans (by rw [← pow_succ']; exact Nat.pow_le_pow_right fits.m_pos lt)

theorem m_le_n : E.m ≤ n := (Nat.le_self_pow (by norm_num) _).trans fits.dimension

theorem e_le_n : E.e ≤ n := (Nat.pow_le_pow_right fits.m_pos (by norm_num)).trans fits.dimension

theorem one_lt_n : 1 < n := by have := fits.le_m; have := fits.m_le_n; omega

theorem n_lt : n < 2 ^ E.χ := (lt_self_pow₀ fits.one_lt_n (by norm_num)).trans_le fits.many_candidates

/-- There are `2 ^ χ / L` bins. -/
theorem card_bins : 2 ^ E.binBits * E.L = 2 ^ E.χ := by
  obtain ⟨l, hl⟩ := fits.power_of_two
  have small : E.L < 2 ^ E.χ := by
    have : 8 * E.L ≤ E.m := Nat.le_mul_of_pos_right _ fits.χ_pos
    have := fits.m_le_n
    have := fits.n_lt
    omega
  rw [hl, Nat.pow_lt_pow_iff_right one_lt_two] at small
  rw [binBits, hl, Nat.log_pow one_lt_two, ← pow_add, Nat.sub_add_cancel small.le]

theorem binBits_le : E.binBits ≤ E.m := by have := fits.mul_χ_le; unfold binBits; omega

/-- With a fixed seed, both rounds have degree `O(m²)`. -/
theorem degree_le : 2 * E.R₁ + 3 ≤ 600 * E.m ^ 2 := by
  have : E.q ^ 2 ≤ (2 * E.m) ^ 2 := Nat.pow_le_pow_left (nextPrime_le fits.m_pos) 2
  have := pow_pos fits.m_pos 2
  simp only [R₁, R₀, T, mul_pow] at *
  omega

theorem R₁_le : E.R₁ ≤ E.m ^ 5 := by have := fits.degree_le; have := fits.absorb 600 2 5; omega

/-- Even at the highest degree, a shortened string has room for `7m³` copies of the formula. -/
theorem room {R : ℕ} (pos : 0 < R) (le : R ≤ E.m ^ 5) : 7 * E.m ^ 3 * (3 * E.T * (R + 12) * leaves R) ≤ E.m ^ 26 := by
  have formula : 128 * leaves R ≤ E.m ^ 17 := (Nat.pow_le_pow_iff_left three_ne_zero).1 <|
    calc (128 * leaves R) ^ 3 ≤ 128 ^ 3 * (2 * E.m ^ 5) ^ 10 := by
          rw [mul_pow]
          exact Nat.mul_le_mul_left _ ((leaves_cube_le pos).trans (by gcongr))
      _ = 128 ^ 3 * 2 ^ 10 * E.m ^ 50 := by ring
      _ ≤ (E.m ^ 17) ^ 3 := by rw [← pow_mul]; exact fits.absorb _ _ _
  have degree : 126 * (R + 12) ≤ 128 * E.m ^ 5 := by linarith [fits.absorb 756 0 5]
  calc _ = E.m ^ 4 * (126 * (R + 12)) * leaves R := by rw [T]; ring
    _ ≤ E.m ^ 4 * (128 * E.m ^ 5) * leaves R := by gcongr
    _ = E.m ^ 9 * (128 * leaves R) := by ring
    _ ≤ E.m ^ 26 := (Nat.mul_le_mul_left _ formula).trans_eq (pow_add ..).symm

/-- Any `2L` candidates have at most `m² / 2` terms in all. -/
theorem few_terms : 2 * (2 * E.L * E.q) ≤ E.m ^ 2 :=
  calc _ ≤ 2 * (2 * E.L * (2 * E.m)) := by gcongr; exact nextPrime_le fits.m_pos
    _ = 8 * E.L * E.m := by ring
    _ ≤ E.m ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ fits.χ_pos)

theorem enough_slots : 2 * E.L * E.χ < E.q := by
  have : E.m ≤ E.q := le_nextPrime _
  have := fits.m_pos
  simp only [m, mul_assoc] at *
  omega

theorem η_le : E.η ≤ 2⁻¹ ^ E.L :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right _ fits.χ_pos)

/-- A further factor `η` outweighs the constant 3. -/
theorem three_mul_η_pow_le (i j : ℕ) (lt : j < i := by norm_num) : 3 * E.η ^ i ≤ E.η ^ j := by
  have small : E.η ≤ 2⁻¹ ^ 2 :=
    fits.η_le.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by linarith [fits.le_L]))
  calc 3 * E.η ^ i ≤ 3 * E.η ^ (j + 1) := by gcongr 3 * ?_; exact pow_le_pow_of_le_one E.η_pos.le (by linarith) lt
    _ = E.η ^ j * (3 * E.η) := by ring
    _ ≤ E.η ^ j := mul_le_of_le_one_right (pow_pos E.η_pos j).le (by linarith)

/-- The correlation `2 ^ (-m³)` can be paid once for each value of `m² / 2` seeds and one output. -/
theorem price {t : ℕ} (few : 2 * t ≤ E.m ^ 2) : ((2 ^ (E.m * t) : ℕ) : ℝ) * (2 ^ E.m * 2⁻¹ ^ E.m ^ 3) ≤ E.η ^ 8 := by
  have exponent : E.m * t + (E.m + E.m) ≤ E.m ^ 3 :=
    calc _ = E.m * (t + 2) := by ring
      _ ≤ E.m * E.m ^ 2 := Nat.mul_le_mul_left _ (by linarith [fits.absorb 4 0 2])
      _ = _ := by ring
  calc _ ≤ ((2 ^ (E.m * t) : ℕ) : ℝ) * (2 ^ E.m * 2⁻¹ ^ (E.m * t + (E.m + E.m))) := by
        gcongr _ * (_ * ?_)
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) exponent
    _ = 2⁻¹ ^ E.m := by push_cast; simp only [pow_add, inv_pow]; field_simp
    _ = E.η ^ 8 := by rw [η, ← pow_mul, m, mul_rotate]

end Fits

end AffineExtractors.Election
