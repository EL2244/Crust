import LearningDnf.Background.Basic
import ThreeXors.Background.Translation.CircuitsSchemesAndMachines

/-! # Real exponents and fractions

Three XORs writes L ≤ n^(e/d) as L^d ≤ n^e and rounds logarithms down. Our statements have real exponents. -/

noncomputable section
namespace LearningDnf.Encryption
open Pke Filter

/-- Fractions with one denominator, such that θ < a/d < 1 and β < b/d < (b + 1)/d ≤ δ. -/
theorem exists_fractions {β δ θ : ℝ} (β_pos : 0 ≤ β) (β_lt : β < δ) (θ_lt : θ < 1) :
    ∃ a b d : ℕ, a < d ∧ θ * d < a ∧ β * d < b ∧ ((b + 1 : ℕ) : ℝ) ≤ δ * d := by
  obtain ⟨a, large⟩ := exists_nat_gt (max (θ / (1 - θ)) (2 / (δ - β)))
  obtain ⟨first, second⟩ := max_lt_iff.1 large
  rw [div_lt_iff₀ (by linarith)] at first second
  have below := Nat.floor_le (show 0 ≤ β * (a + 1) by positivity)
  have above := Nat.lt_floor_add_one (β * (a + 1))
  refine ⟨a, ⌊β * (a + 1)⌋₊ + 1, a + 1, a.lt_succ_self, ?_, ?_, ?_⟩ <;> push_cast <;> nlinarith

theorem le_floor_of_pow_le {L n d e : ℕ} {δ : ℝ} (h : L ^ d ≤ n ^ e) (d_pos : 0 < d) (n_pos : 0 < n) (le : (e : ℝ) ≤ δ * d) :
    L ≤ ⌊(n : ℝ) ^ δ⌋₊ :=
  Nat.le_floor <| le_of_pow_le_pow_left₀ d_pos.ne' (Real.rpow_nonneg (Nat.cast_nonneg n) δ) <|
    calc (L : ℝ) ^ d ≤ (n : ℝ) ^ (e : ℝ) := by exact_mod_cast h
      _ ≤ (n : ℝ) ^ (δ * d) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n_pos) le
      _ = _ := Real.rpow_mul_natCast (Nat.cast_nonneg n) δ d

theorem logb_le_log2_succ {t : ℕ} (pos : 0 < t) : Real.logb 2 t ≤ (t.log2 + 1 : ℕ) := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.2 pos), Real.rpow_natCast]
  exact_mod_cast Nat.lt_log2_self.le

/-- If β < b/d, then for large t the size 2^((log t)^β) is at most 2^L for a level L ≤ ⌊log t⌋^(b/d). -/
theorem eventually_level {β : ℝ} {b d : ℕ} (lt : max 1 β * d < b) :
    ∀ᶠ t : ℕ in atTop, ∃ L, L ^ d ≤ t.log2 ^ b ∧ ⌈(2 : ℝ) ^ Real.logb 2 t ^ β⌉₊ ≤ 2 ^ L := by
  have pos : 0 ≤ max 1 β := zero_le_one.trans (le_max_left ..)
  have fits := ((upExp_ceil_rpow pos).comp (UpExp.id.add_const zero_le_one 1) pos zero_le_one).eventually_pow_le
    (a := b) (b := d) (by rwa [mul_one])
  filter_upwards [tendsto_log2.eventually fits, eventually_ge_atTop 2] with t fits two_le
  have one_le : 1 ≤ Real.logb 2 t :=
    le_trans (by exact_mod_cast (Nat.le_log2 (k := 1) (by omega)).2 two_le) (Real.log2_le_logb t)
  refine ⟨_, fits, Nat.ceil_le.2 ?_⟩
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two <| (Real.rpow_le_rpow_of_exponent_le one_le (le_max_right 1 β)).trans <|
    (Real.rpow_le_rpow (by linarith) (logb_le_log2_succ (by omega)) pos).trans (Nat.le_ceil _)

end LearningDnf.Encryption
