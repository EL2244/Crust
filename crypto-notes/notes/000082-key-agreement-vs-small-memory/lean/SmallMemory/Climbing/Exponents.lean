import Shared.LinearAlgebra.Numerical
import Shared.LinearAlgebra.Logb

/-!
# Keeping track of exponents

The estimates of Section 8 multiply many factors, each of which is bounded by a power of two. These rules add up the exponents.
-/

noncomputable section
namespace SmallMemory

/-- `0 ≤ a ≤ 2 ^ x`. -/
structure LogLE (a x : ℝ) : Prop where
  nonneg : 0 ≤ a
  le : a ≤ 2 ^ x

theorem two_rpow_pos (x : ℝ) : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos two_pos x

theorem two_rpow_le {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ 2 ^ y := Real.rpow_le_rpow_of_exponent_le one_le_two h

namespace LogLE
variable {a b x y : ℝ}

theorem mono (h : LogLE a x) (le : x ≤ y) : LogLE a y := ⟨h.nonneg, h.le.trans (two_rpow_le le)⟩

theorem of_le (h : LogLE a x) (nonneg : 0 ≤ b) (le : b ≤ a) : LogLE b x := ⟨nonneg, le.trans h.le⟩

theorem nat {m : ℕ} (h : m ≤ (2 : ℝ) ^ x) : LogLE m x := ⟨m.cast_nonneg, h⟩

theorem rpow (x : ℝ) : LogLE (2 ^ x) x := ⟨(two_rpow_pos x).le, le_rfl⟩

theorem two_pow (m : ℕ) : LogLE (2 ^ m) m := Real.rpow_natCast 2 m ▸ rpow m

theorem two : LogLE 2 1 := by simpa using rpow 1

theorem three : LogLE 3 1.6 := ⟨by norm_num, by numerical⟩

theorem four : LogLE 4 2 := ⟨by norm_num, by norm_num⟩

theorem e : LogLE (Real.exp 1) 1.5 := ⟨(Real.exp_pos 1).le, by numerical⟩

theorem exp (hx : 0 ≤ x) : LogLE (Real.exp x) (1.5 * x) := ⟨(Real.exp_pos x).le, by
  rw [← Real.exp_one_rpow, Real.rpow_mul two_pos.le]
  exact Real.rpow_le_rpow e.nonneg e.le hx⟩

theorem mul (ha : LogLE a x) (hb : LogLE b y) : LogLE (a * b) (x + y) :=
  ⟨mul_nonneg ha.nonneg hb.nonneg, Real.rpow_add two_pos x y ▸ mul_le_mul ha.le hb.le hb.nonneg (two_rpow_pos x).le⟩

theorem div (ha : LogLE a x) (hb : 2 ^ y ≤ b) : LogLE (a / b) (x - y) :=
  ⟨div_nonneg ha.nonneg ((two_rpow_pos y).le.trans hb),
    Real.rpow_sub two_pos x y ▸ div_le_div₀ (two_rpow_pos x).le ha.le (two_rpow_pos y) hb⟩

theorem pow (h : LogLE a x) (m : ℕ) : LogLE (a ^ m) (x * m) :=
  ⟨pow_nonneg h.nonneg m, by rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]; exact pow_le_pow_left₀ h.nonneg h.le m⟩

theorem add (ha : LogLE a x) (hb : LogLE b x) : LogLE (a + b) (x + 1) :=
  ⟨add_nonneg ha.nonneg hb.nonneg, by rw [Real.rpow_add two_pos, Real.rpow_one]; linarith [ha.le, hb.le]⟩

theorem add_one (h : LogLE a x) (hx : 0 ≤ x) : LogLE (a + 1) (x + 1) := h.add ⟨zero_le_one, Real.one_le_rpow one_le_two hx⟩

theorem ceil (hx : 0 ≤ x) : LogLE ⌈(2 : ℝ) ^ x⌉₊ (x + 1) :=
  ((rpow x).add_one hx).of_le (Nat.cast_nonneg _) (Nat.ceil_lt_add_one (two_rpow_pos x).le).le

theorem ceil_sub_one (x : ℝ) : LogLE (⌈(2 : ℝ) ^ x⌉₊ - 1 : ℕ) x :=
  nat (Nat.lt_ceil.1 (Nat.sub_one_lt (Nat.ceil_pos.2 (two_rpow_pos x)).ne')).le

end LogLE
end SmallMemory
