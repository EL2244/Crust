import QuantumIdealCipher.Universal.Growing
import QuantumIdealCipher.Square.Counting
import QuantumIdealCipher.Worlds.Sizes

/-! # The sizes in the analysis of the universal simulator

For `q` queries, the shared table has `s = O(q)` cells, as in the main theorem. The shared pool and the cipher's table
have the size `A s³`. -/

noncomputable section
namespace QuantumIdealCipher.Growing
open Compressed
variable {net : Network} {q j : ℕ}

/-- The constants of the analysis, for `r` rounds. -/
structure Constants (r : ℕ) where
  /-- The constant in the costs of the simulator and of `Ψ`. -/
  a : ℕ
  /-- The constant in the size of the pool of one call. -/
  p : ℕ
  /-- The constant in the sizes of the shared pool and of the cipher's table. -/
  A : ℕ
  pos : 1 ≤ a
  draws : a * (r + 1) ^ 2 ≤ p
  room : 2 * (a + p) + 2 ≤ A

/-- The order of the main error. -/
def error (s n : ℕ) : ℝ := s ^ 4 / 2 ^ (n / 4 : ℝ)

/-- The error of a compressed oracle with `O(s³)` cells is of the order of the square of the main error. -/
theorem tableError_le_sq {σ : Shape} {t A s : ℕ} (n : ℕ) (pos : 1 ≤ σ.width) (hs : 1 ≤ s) (small : t ≤ A * s ^ 3) :
    t * queryError σ t n ≤ (8 * A ^ 3 : ℕ) * error s n ^ 2 := by
  have power : s ^ 5 ≤ (s ^ 4) ^ 2 := (Nat.pow_le_pow_right hs (by omega)).trans_eq (pow_mul s 4 2)
  have root : √((s : ℝ) ^ 5) ≤ s ^ 4 := by exact_mod_cast sqrt_le_of_le_sq power
  refine (tableError_le n pos le_rfl hs small).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine pow_le_pow_left₀ (squareError_nonneg ..) ?_ 2
  rw [squareError, error, Nat.cast_one, one_mul]
  gcongr

theorem error_nonneg (s n : ℕ) : 0 ≤ error s n := by
  unfold error
  positivity

theorem mul_error_le {s k : ℕ} (C n : ℕ) (linear : s ≤ k * q) :
    C * error s n ≤ (C * k ^ 4 : ℕ) * q ^ 4 / 2 ^ (n / 4 : ℝ) := by
  rw [error, ← mul_div_assoc]
  gcongr ?_ / _
  exact_mod_cast (Nat.mul_le_mul_left C (Nat.pow_le_pow_left linear 4)).trans_eq (by rw [mul_pow, mul_assoc])

theorem cells_le (net : Network) (q j : ℕ) (hj : j < q) : cells net j ≤ net.cells q :=
  calc (net.r + 1) * (j + 1) ≤ 4 * net.r * q := Nat.mul_le_mul (by linarith [NeZero.pos net.r]) hj
    _ ≤ net.cells q := Nat.le_add_left ..

namespace Constants
variable (c : Constants net.r)

/-- The size of the shared pool, and of the cipher's table. -/
abbrev size (q : ℕ) : ℕ := c.A * net.cells q ^ 3

theorem pool_le (q j : ℕ) (hj : j < q) : pool c.p j ≤ c.size q :=
  Nat.mul_le_mul (by linarith [c.room, c.pos, c.p.zero_le]) (Nat.pow_le_pow_left (hj.trans_le (net.le_cells q)) 3)

/-- After `j` calls, the pool still has room for `Ψ`. -/
theorem height_le (hq : 1 ≤ q) (hj : j ≤ q) : c.p * j ^ 3 + c.a * net.cells q ^ 2 ≤ c.size q := by
  have room := c.room
  calc _ ≤ c.p * net.cells q ^ 3 + c.a * net.cells q ^ 3 :=
        add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hj.trans (net.le_cells q)) 3))
          (monomial_le (hq.trans (net.le_cells q)) le_rfl (by omega))
    _ ≤ c.size q := (add_mul ..).ge.trans (Nat.mul_le_mul_right _ (by omega))

theorem cells_lt (hq : 1 ≤ q) : net.cells q + c.a * net.cells q ^ 2 < c.size q :=
  cells_lt_cubic (hq.trans (net.le_cells q)) (by linarith [c.room, c.pos, c.p.zero_le])

/-- The cipher's table has two cells for each query that the simulator ever makes. -/
theorem queries_le {q' : ℕ} (few : q' ≤ q) : 2 * (q' * (c.a * net.cells q ^ 2)) ≤ c.size q := by
  have room := c.room
  calc _ = 2 * c.a * (net.cells q ^ 2 * q') := by ring
    _ ≤ c.size q := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (few.trans (net.le_cells q)))

/-- With the work words of `q` circuits, the memory still has `O(s⁴)` words. -/
theorem words_le {w : ℕ} (hq : 1 ≤ q)
    (own : w ≤ net.cells q * 2 + 2 * c.size q + q * (c.a * net.cells q ^ 2 + 2 * c.size q)) :
    c.size q + c.size q + w ≤ (6 * c.A + c.a + 2) * net.cells q ^ 4 := by
  have le_cells := net.le_cells q
  unfold size at own ⊢
  generalize net.cells q = s at *
  linarith [Nat.mul_le_mul_right (c.a * s ^ 2 + 2 * (c.A * s ^ 3)) le_cells, Nat.le_self_pow four_ne_zero s,
    monomial_le (a := 4 * c.A + c.a) (i := 3) (j := 4) (hq.trans le_cells) le_rfl (by omega)]

/-- The constant in the error of the middle step. -/
def middle {r : ℕ} (c : Constants r) : ℕ := 552 * Setting.costConstant r c.a (6 * c.A + c.a + 2)

end Constants
end QuantumIdealCipher.Growing
