import Shared.Complexity.PolyTime
import Shared.LinearAlgebra.GrowthTactic

/-! # Sizes with real exponents that can be computed -/

noncomputable section
namespace OilAndVinegar
open Complexity Filter

/-- A constant factor is absorbed by any gain in the exponent. -/
theorem const_mul_le_rpow {f : ℕ → ℕ} {x y : ℝ} (C : ℕ) (small : ∀ᶠ n : ℕ in atTop, f n ≤ (n : ℝ) ^ x) (gain : x < y) :
    ∀ᶠ n : ℕ in atTop, (C * f n : ℕ) ≤ (n : ℝ) ^ y := by
  growth

theorem const_mul_le_self {f : ℕ → ℕ} {x : ℝ} (C : ℕ) (small : ∀ᶠ n : ℕ in atTop, f n ≤ (n : ℝ) ^ x) (gain : x < 1) :
    ∀ᶠ n in atTop, C * f n ≤ n := by
  simpa only [Real.rpow_one, Nat.cast_le] using const_mul_le_rpow C small gain

theorem rpow_le_div {x : ℝ} (gain : x < 1) (C : ℕ) [NeZero C] : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ x ≤ (n / C : ℕ) := by
  have positive := Nat.pos_of_ne_zero (NeZero.ne C)
  growth

theorem ptime_floor_rpow (p : ℕ) {q : ℕ} (hq : q ≠ 0) : PTime enc fun n : ℕ => ⌊(n : ℝ) ^ (p / q : ℝ)⌋₊ := by
  refine PTime.congr (f := fun n : ℕ => Nat.nthRoot q (n ^ p)) (.nthRoot (by polytime) q) fun n => ?_
  refine eq_of_forall_le_iff fun k => ?_
  rw [Nat.le_nthRoot_iff hq, Nat.le_floor_iff (by positivity), div_eq_mul_inv, Real.rpow_mul n.cast_nonneg,
    Real.le_rpow_inv_iff_of_pos k.cast_nonneg (by positivity) (by positivity), Real.rpow_natCast, Real.rpow_natCast]
  norm_cast

/-- Between any two powers of `n` lies a function that can be computed in polynomial time. -/
theorem exists_ptime_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ f : ℕ → ℕ, PTime enc f ∧ (∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a ≤ f n) ∧ ∀ᶠ n : ℕ in atTop, f n ≤ (n : ℝ) ^ b := by
  obtain ⟨x, above, below⟩ := exists_rat_btwn hab
  have positive : (0 : ℝ) < x := ha.trans_lt above
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (by exact_mod_cast positive.le : 0 ≤ x))
  have fraction : (x : ℝ) = p / x.den := by rw [Rat.cast_def, hp, Int.cast_natCast]
  have fast := ptime_floor_rpow p x.den_nz
  rw [← fraction] at fast
  generalize (x : ℝ) = y at *
  exact ⟨_, fast, by growth, by growth⟩

/-- A constant can be raised to a logarithmic power. -/
theorem ptime_const_pow {α : Type} {e : α → Tree} (B : ℕ) {D : α → ℕ} (hD : PTime e D)
    (small : PBound e fun a => 2 ^ D a) : PTime e fun a => B ^ D a :=
  .powNat (.const B) hD <| (small.pow B).of_le fun a => by
    rw [pow_right_comm]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

/-- Between any two powers of `n` lies a power `B ^ D` of a given base, with an exponent that can be computed. -/
theorem exists_ptime_exponent {B : ℕ} (hB : 2 ≤ B) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ D : ℕ → ℕ, PTime enc D ∧ (PBound enc fun n => 2 ^ D n) ∧ Tendsto D atTop atTop ∧
      ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a ≤ (B ^ D n : ℕ) ∧ (B ^ D n : ℕ) ≤ (n : ℝ) ^ b := by
  obtain ⟨f, hf, large, small⟩ := exists_ptime_between (a := (a + b) / 2) (b := b) (by linarith) (by linarith)
  have grows : Tendsto f atTop atTop := by growth
  have slack : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a * B ≤ f n := by growth
  refine ⟨fun n => Nat.log B (f n), by polytime,
    (hf.pbound.add (.const 1)).of_le fun n => (Nat.pow_le_pow_left hB _).trans (Nat.pow_log_le_add_one ..),
    (Nat.tendsto_log_atTop hB).comp grows, ?_⟩
  filter_upwards [slack, small, grows.eventually (eventually_gt_atTop 0)] with n slack small positive
  have next : (f n : ℝ) ≤ (B ^ Nat.log B (f n) : ℕ) * B := by exact_mod_cast (Nat.lt_pow_succ_log_self hB (f n)).le
  exact ⟨le_of_mul_le_mul_right (slack.trans next) (by positivity),
    (Nat.cast_le.2 (Nat.pow_log_le_self B positive.ne')).trans small⟩

end OilAndVinegar
