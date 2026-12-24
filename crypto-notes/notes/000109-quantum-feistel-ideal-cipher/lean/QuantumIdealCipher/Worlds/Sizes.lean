import QuantumIdealCipher.Chains.Size
import QuantumIdealCipher.Oracles.Soundness

/-! # The sizes of the tables, and of the errors

This file has the arithmetic of the main theorem. For `q` queries the simulator's tables have `s` cells, where `s` is of
order `q` for the Feistel network and `q³` for Even–Mansour. The main error is `q s^(5/2) / N^(1/4)`. A compressed
oracle with `O(s³)` cells has an error of the order of its square. -/

noncomputable section
namespace QuantumIdealCipher
open Compressed

/-- The order of the error in going round the square `q` times, with tables of `s` cells. -/
def squareError (q s n : ℕ) : ℝ := q * √((s : ℝ) ^ 5) / 2 ^ (n / 4 : ℝ)

theorem squareError_nonneg (q s n : ℕ) : 0 ≤ squareError q s n := by
  unfold squareError
  positivity

namespace Network
variable (net : Network) {q : ℕ}

/-- The tables grow as this power of the number of queries: 1 for the Feistel network, and 3 for Even–Mansour. -/
def degree : ℕ := 5 - 2 * net.d

/-- The number of cells for `q` queries. -/
def cells (q : ℕ) : ℕ := net.capacity (net.r * q) + 4 * net.r * q

/-- The order of the advantage. The power of `q` is 7/2 for the Feistel network, and 17/2 for Even–Mansour. -/
def error (q n : ℕ) : ℝ := q ^ (1 + net.degree * 5 / 2 : ℝ) / 2 ^ (n / 4 : ℝ)

theorem error_nonneg (q n : ℕ) : 0 ≤ net.error q n := by
  unfold error
  positivity

/-- There is room for the rounds that the real world evaluates. -/
theorem rounds_le_cells {q' : ℕ} (few : q' ≤ q) : 2 * (q' * (2 * net.r)) ≤ net.cells q :=
  calc 2 * (q' * (2 * net.r)) = 4 * net.r * q' := by ring
    _ ≤ 4 * net.r * q := Nat.mul_le_mul_left _ few
    _ ≤ net.cells q := Nat.le_add_left ..

/-- There is room for their closure. -/
theorem capacity_le_cells (hq : 1 ≤ q) : net.capacity (net.r * q) + 2 * net.r ≤ net.cells q := by
  have := Nat.le_mul_of_pos_right (4 * net.r) hq
  unfold cells
  omega

theorem le_cells (q : ℕ) : q ≤ net.cells q := by
  have bounds := net.bounds
  exact (Nat.le_mul_of_pos_left q (by omega : 0 < 4 * net.r)).trans (Nat.le_add_left ..)

theorem cells_le (r : ℕ) : ∃ k, ∀ (net : Network) (q : ℕ), net.r = r → net.cells q ≤ k * q ^ net.degree := by
  refine ⟨(r + 2) ^ 2 * r ^ 3 + 4 * r, ?_⟩
  rintro net q rfl
  have bounds := net.bounds
  have degree : 1 ≤ net.degree ∧ net.degree ≤ 3 := by
    unfold degree
    omega
  have rounds : net.r ^ net.degree ≤ net.r ^ 3 := Nat.pow_le_pow_right (by omega) degree.2
  have queries : q ≤ q ^ net.degree := Nat.le_self_pow (by omega) q
  calc net.cells q = (net.r + 2) ^ 2 * (net.r ^ net.degree * q ^ net.degree) + 4 * net.r * q := by
        rw [← mul_pow]
        rfl
    _ ≤ (net.r + 2) ^ 2 * (net.r ^ 3 * q ^ net.degree) + 4 * net.r * q ^ net.degree :=
        add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ rounds)) (Nat.mul_le_mul_left _ queries)
    _ = _ := by ring

/-- The main error, in terms of `q` alone. -/
theorem squareError_le {s k : ℕ} (n : ℕ) (hq : 1 ≤ q) (small : s ≤ k * q ^ net.degree) :
    squareError q s n ≤ k ^ 5 * net.error q n := by
  have fifth : s ^ 5 ≤ (k ^ 5) ^ 2 * q ^ (net.degree * 5) :=
    calc s ^ 5 ≤ (k * q ^ net.degree) ^ 5 := Nat.pow_le_pow_left small 5
      _ = k ^ 5 * q ^ (net.degree * 5) := by rw [mul_pow, pow_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero _)
  have root : √((s : ℝ) ^ 5) ≤ k ^ 5 * (q : ℝ) ^ (net.degree * 5 / 2 : ℝ) :=
    calc √((s : ℝ) ^ 5) ≤ √(((k : ℝ) ^ 5) ^ 2 * (q : ℝ) ^ (net.degree * 5)) :=
          Real.sqrt_le_sqrt (by exact_mod_cast fifth)
      _ = _ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow,
            ← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul q.cast_nonneg, Nat.cast_mul, mul_one_div, Nat.cast_ofNat]
  rw [squareError, error, Real.rpow_add (Nat.cast_pos.2 hq), Real.rpow_one]
  calc _ ≤ q * (k ^ 5 * (q : ℝ) ^ (net.degree * 5 / 2 : ℝ)) / 2 ^ (n / 4 : ℝ) := by gcongr
    _ = _ := by ring

end Network

/-- The error of a compressed oracle with `O(s³)` cells is of the order of the square of the main error. -/
theorem tableError_le {σ : Shape} {t a q s : ℕ} (n : ℕ) (pos : 1 ≤ σ.width) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (small : t ≤ a * s ^ 3) : t * queryError σ t n ≤ (8 * a ^ 3 : ℕ) * squareError q s n ^ 2 := by
  have answers : ((2 : ℝ) ^ (n / 4 : ℝ)) ^ 4 ≤ Fintype.card (σ.Block (Word n)) := by
    have exponent : (n / 4 : ℝ) * (4 : ℕ) = n := by
      push_cast
      ring
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, exponent, Real.rpow_natCast]
    simpa using le_self_pow₀ (one_le_pow₀ (one_le_two (α := ℝ)) (n := n)) (Nat.ne_of_gt pos)
  have cube : t ^ 3 ≤ (a ^ 3) ^ 2 * (q ^ 4 * s ^ 10) :=
    calc t ^ 3 ≤ (a * s ^ 3) ^ 3 := Nat.pow_le_pow_left small 3
      _ = a ^ 3 * (1 * s ^ 9) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _)
          (Nat.mul_le_mul (Nat.pow_pos hq) (Nat.pow_le_pow_right hs (by omega)))
  have fifth : √((s : ℝ) ^ 5) ^ 2 = (s : ℝ) ^ 5 := Real.sq_sqrt (by positivity)
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  calc _ = 48 * (t : ℝ) ^ 3 / Fintype.card (σ.Block (Word n)) := by
        rw [queryError, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
    _ ≤ 64 * (((a : ℝ) ^ 3) ^ 2 * (q ^ 4 * s ^ 10)) / ((2 : ℝ) ^ (n / 4 : ℝ)) ^ 4 :=
        div_le_div₀ (by positivity) (mul_le_mul (by norm_num) (by exact_mod_cast cube) (by positivity) (by norm_num))
          (by positivity) answers
    _ = 64 * (((a : ℝ) ^ 3) ^ 2 * (q ^ 4 * (√((s : ℝ) ^ 5) ^ 2) ^ 2)) / ((2 : ℝ) ^ (n / 4 : ℝ)) ^ 4 := by
        rw [fifth]
        ring
    _ = _ := by
        rw [squareError]
        push_cast
        ring

/-- The triangle inequality for three steps. -/
theorem abs_sub_le_of_steps {p₀ p₁ p₂ p₃ ε₁ ε₂ ε₃ : ℝ} (first : |p₀ - p₁| ≤ ε₁) (middle : |p₁ - p₂| ≤ ε₂)
    (last : |p₂ - p₃| ≤ ε₃) : |p₀ - p₃| ≤ ε₁ + ε₂ + ε₃ := by
  linarith [abs_sub_le p₀ p₁ p₂, abs_sub_le p₀ p₂ p₃]

/-- In a bound on something that is at most one, the square of the error may be replaced by the error. -/
theorem le_mul_of_le_one {x ε : ℝ} {A B C : ℕ} (trivial : x ≤ 1) (nonneg : 0 ≤ ε)
    (bound : x ≤ A * ε ^ 2 + B * ε + C * ε ^ 2) : x ≤ (A + B + C + 1 : ℕ) * ε := by
  rcases le_total 1 ε with large | small
  · exact trivial.trans (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (by omega)) large)
  have square : ε ^ 2 ≤ ε := pow_le_of_le_one nonneg small two_ne_zero
  calc x ≤ A * ε + B * ε + C * ε := bound.trans (by gcongr)
    _ ≤ _ := by
        push_cast
        linarith

end QuantumIdealCipher
