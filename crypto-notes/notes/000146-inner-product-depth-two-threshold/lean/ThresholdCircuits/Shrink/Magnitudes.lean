import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Logb

/-!
# Orders of magnitude

Sizes and numbers of terms matter only up to polynomials, so we record just their double logarithm. A number has
*magnitude* `x` if it is at most `2 ^ 2 ^ x`. A sum or a product raises the magnitude by 1, and a fixed polynomial
raises it by a constant. In this way nearly all conditions on the parameters become linear.
-/

namespace ThresholdCircuits.Magnitude

open Filter Shared

/-- The largest number of magnitude `x`. -/
def mag (x : ℕ) : ℕ := 2 ^ 2 ^ x

variable {a b x y z : ℕ}

theorem le_two_pow (ha : a ≤ 2 ^ x) (h : x ≤ z := by omega) : a ≤ 2 ^ z := ha.trans (Nat.pow_le_pow_right two_pos h)

theorem mul_le_two_pow (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) (h : x + y ≤ z := by omega) : a * b ≤ 2 ^ z :=
  le_two_pow ((Nat.mul_le_mul ha hb).trans (pow_add ..).ge) h

theorem add_le_two_pow (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) (h : x < z ∧ y < z := by omega) : a + b ≤ 2 ^ z := by
  have := Nat.pow_le_pow_right two_pos h.1
  have := Nat.pow_le_pow_right two_pos h.2
  simp only [Nat.pow_succ] at *
  omega

theorem le_two_pow_of_le (h : a ≤ z := by omega) : a ≤ 2 ^ z := h.trans z.lt_two_pow_self.le

/-- A number can be rounded up to a power of 2. -/
theorem exists_two_pow_near {n j : ℕ} (pos : 0 < n) (h : n ≤ 2 ^ j) : ∃ i ≤ j, n ≤ 2 ^ i ∧ 2 ^ i ≤ 2 * n :=
  ⟨Nat.clog 2 n, Nat.clog_le_of_le_pow h, Nat.le_pow_clog one_lt_two n, (Nat.pow_clog_lt_mul one_lt_two pos).le⟩

theorem two_le_mag (x : ℕ) : 2 ≤ mag x := Nat.pow_le_pow_right two_pos x.two_pow_pos

theorem mag_pos (x : ℕ) : 0 < mag x := Nat.two_pow_pos _

theorem mag_lt_mag (h : x < z := by omega) : mag x < mag z :=
  Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two h)

theorem two_pow_le_mag (ha : a ≤ 2 ^ x) (h : x ≤ z := by omega) : 2 ^ a ≤ mag z :=
  Nat.pow_le_pow_right two_pos (le_two_pow ha h)

theorem le_mag (ha : a ≤ mag x) (h : x ≤ z := by omega) : a ≤ mag z := ha.trans (two_pow_le_mag le_rfl h)

theorem le_mag_of_le_two_pow (ha : a ≤ 2 ^ x) (h : x ≤ z := by omega) : a ≤ mag z :=
  (le_two_pow ha h).trans Nat.lt_two_pow_self.le

theorem le_mag_of_le (h : a ≤ z := by omega) : a ≤ mag z := le_mag_of_le_two_pow (le_two_pow_of_le h) le_rfl

theorem mul_le_mag (ha : a ≤ mag x) (hb : b ≤ mag y) (h : x < z ∧ y < z := by omega) : a * b ≤ mag z :=
  mul_le_two_pow ha hb (add_le_two_pow le_rfl le_rfl h)

theorem add_le_mag (ha : a ≤ mag x) (hb : b ≤ mag y) (h : x < z ∧ y < z := by omega) : a + b ≤ mag z :=
  (add_le_add ha hb).trans ((add_le_mul (two_le_mag x) (two_le_mag y)).trans (mul_le_mag le_rfl le_rfl h))

theorem pow_le_mag (ha : a ≤ mag x) (hb : b ≤ 2 ^ y) (h : x + y ≤ z := by omega) : a ^ b ≤ mag z :=
  calc a ^ b ≤ (2 ^ 2 ^ x) ^ b := Nat.pow_le_pow_left ha b
    _ = 2 ^ (2 ^ x * b) := (pow_mul ..).symm
    _ ≤ mag z := Nat.pow_le_pow_right two_pos (mul_le_two_pow le_rfl hb h)

theorem four_pow_le_mag (x : ℕ) : 2 ^ (2 * x) ≤ mag (x + 1) :=
  Nat.pow_le_pow_right two_pos (by have := x.lt_two_pow_self; omega)

variable {P : ℕ → ℕ}

/-- A polynomial is at most a constant power. -/
theorem eventually_le_pow (hP : PolyBounded P) : ∀ᶠ c : ℕ in atTop, ∀ S, 2 ≤ S → P S ≤ S ^ c := by
  obtain ⟨a, h⟩ := hP.exists_le_pow
  filter_upwards [eventually_ge_atTop a] with c hc S hS using (h S hS).trans (Nat.pow_le_pow_right (by omega) hc)

/-- A polynomial raises the magnitude by a constant. -/
theorem eventually_le_mag_add (hP : PolyBounded P) : ∀ᶠ c in atTop, ∀ x, P (mag x) ≤ mag (x + c) := by
  filter_upwards [eventually_le_pow hP] with c h x
  exact (h _ (two_le_mag x)).trans (pow_le_mag le_rfl c.lt_two_pow_self.le le_rfl)

theorem eventually_le_two_pow (hP : QuasiPolyBounded P) : ∀ᶠ x in atTop, P x ≤ 2 ^ x := by growth

/-- A quasi-polynomial in `2 ^ x` has magnitude `x`, with much room to spare. -/
theorem eventually_le_mag (hP : QuasiPolyBounded P) (a : ℕ) :
    ∀ᶠ x in atTop, ∀ N ≤ 2 ^ (a * x), P N ≤ mag x := by
  obtain ⟨c, hc⟩ := hP
  filter_upwards [eventually_le_two_pow (P := fun x => (a * x) ^ c + c) (by fun_prop)] with x hx N hN
  have log : Nat.log 2 N ≤ a * x := (Nat.log_mono_right hN).trans (Nat.log_pow one_lt_two _).le
  exact (hc N).trans (Nat.pow_le_pow_right two_pos (le_trans (by gcongr) hx))

end ThresholdCircuits.Magnitude
