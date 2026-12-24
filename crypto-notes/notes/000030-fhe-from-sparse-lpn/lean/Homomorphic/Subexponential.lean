import Homomorphic.Construction

/-! # Subexponential security (Theorem 10.1) -/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Filter Real Shared

theorem two_pow_div_le (r j : ℕ) : ((2 ^ (r / j) : ℕ) : ℝ) ≤ (2 ^ (1 / j : ℝ)) ^ r := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast, ← rpow_natCast, ← rpow_mul zero_le_two, one_div_mul_eq_div]
  exact rpow_le_rpow_of_exponent_le one_le_two Nat.cast_div_le

/-- With `M ≤ n ^ (1 / j)`, a power `n ^ x` exceeds `M ^ a` by more than any power of `log n`, if `a / j < x`. -/
theorem eventually_blocks_le {j : ℕ} {x : ℝ} (a b : ℕ) (lt : 1 / j * a < x) (C : ℝ) :
    ∀ᶠ r : ℕ in atTop, C * ((2 ^ (r / j) : ℕ) ^ a * r ^ b) ≤ (2 ^ x) ^ r := by
  filter_upwards [eventually_mul_pow_le (by positivity) (rpow_lt_rpow_of_exponent_lt one_lt_two lt) |C| b] with r small
  rw [rpow_mul zero_le_two, rpow_natCast, pow_right_comm] at small
  have := pow_le_pow_left₀ (Nat.cast_nonneg _) (two_pow_div_le r j) a
  calc _ ≤ |C| * (((2 ^ (1 / j : ℝ)) ^ r) ^ a * r ^ b) :=
        mul_le_mul (le_abs_self C) (mul_le_mul_of_nonneg_right this (by positivity)) (by positivity) (abs_nonneg C)
    _ ≤ _ := by linarith

/-- The parameters of Theorem 10.1: about `n ^ γ` blocks and copies, for `γ = 1 / j`, and a margin of `n ^ (ν - μ)`. -/
def polynomial {k : ℕ} {μ ν : ℚ} (three : 3 ≤ k) (pos : 0 < μ) (gap : μ < ν) (lt : ν < 1) {j : ℕ} (quiet : 1 / j * 4 < (ν - μ : ℝ))
    (short : 1 / j < sampleExponent k μ - 1) : Tuning :=
  have rate (ρ : ℕ) : ((2 : ℝ) ^ (μ : ℝ)) ^ ρ * (2 ^ (ν - μ : ℝ)) ^ ρ = (2 ^ (ν : ℝ)) ^ ρ := by
    rw [← mul_pow, ← rpow_add two_pos, add_sub_cancel]
  { k := k
    μ := μ
    M r := 2 ^ (r / j)
    margin ρ := (2 ^ (ν - μ : ℝ)) ^ ρ
    three_le := three
    μ_pos := pos
    μ_lt_one := gap.trans lt
    M_pos := .of_forall fun _ => Nat.one_le_two_pow
    M_small := by simpa using eventually_blocks_le (j := j) 1 0 (by rwa [Nat.cast_one, mul_one]) 4
    margin_mono _ _ := pow_le_pow_right₀ (one_le_rpow one_le_two (sub_nonneg.2 (by exact_mod_cast gap.le)))
    margin_small := .of_forall fun ρ => (rate ρ).trans_le (pow_le_pow_left₀ (by positivity) (base_lt_two lt).le ρ)
    margin_changes := eventually_blocks_le 3 9 (by push_cast; linarith [one_div_nonneg.2 (j.cast_nonneg (α := ℝ))])
    margin_products := eventually_blocks_le 4 6 (by exact_mod_cast quiet)
    M_time := .powNat (.const 2) (by ptime) ((pbound_two_pow_clog .self).two_pow_of_le fun _ => Nat.div_le_self _ _)
    noise_time := (ptime_floor_rpow (n := fun n => 2 ^ Nat.clog 2 n) (pos.trans gap).le (.const 1) (by ptime)).congr
      fun n => by rw [two_pow_rpow, rate, Nat.cast_one, one_mul] }

/-- For large `n`, the number `M` of blocks exceeds any multiple of `n ^ (1 / 2j) + log n`. -/
theorem eventually_le_blocks {j : ℕ} (pos : 0 < j) (c : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ m, m ^ (2 * j) ≤ 2 ^ r → (m + r) * c ≤ 2 ^ (r / j) := by
  filter_upwards [(Nat.tendsto_div_const_atTop pos.ne').eventually
    ((eventually_poly_le one_lt_two (4 * j * c : ℕ) 1).and (eventually_gt_atTop (8 * c ^ 2)))] with r ⟨logarithm, large⟩ m root
  have logarithm : 4 * j * c * (r / j) ^ 1 ≤ 2 ^ (r / j) := by exact_mod_cast logarithm
  have next := (Nat.lt_mul_div_succ r pos).le
  generalize r / j = t at *
  have square : m ^ 2 ≤ 2 ^ (t + 1) := (Nat.pow_le_pow_iff_left pos.ne').1 (by
    rw [← pow_mul, ← pow_mul']
    exact root.trans (Nat.pow_le_pow_right two_pos next))
  have : 2 * (m * c) ≤ 2 ^ t := (Nat.pow_le_pow_iff_left two_ne_zero).1 <|
    calc _ = 4 * c ^ 2 * m ^ 2 := by ring
      _ ≤ 4 * c ^ 2 * 2 ^ (t + 1) := Nat.mul_le_mul_left _ square
      _ = 8 * c ^ 2 * 2 ^ t := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ (large.trans t.lt_two_pow_self).le).trans (sq _).ge
  have : r * c ≤ j * (t + t) * c := Nat.mul_le_mul_right c (next.trans (Nat.mul_le_mul_left j (by omega)))
  linarith

/-- **Theorem 10.1.** -/
theorem subexponential_theorem : SubexponentialTheorem := by
  intro k μ ν three pos gap lt ⟨σ, below, ζ, ζ_pos, hard⟩
  have surplus := sub_pos.2 (one_lt_sampleExponent three (gap.trans lt))
  have margin : (0 : ℝ) < ν - μ := sub_pos.2 (by exact_mod_cast gap)
  obtain ⟨j, small⟩ := exists_nat_one_div_lt (lt_min (lt_min (div_pos margin four_pos) surplus) (lt_min ζ_pos one_pos))
  simp only [lt_min_iff, lt_div_iff₀ (four_pos (α := ℝ)), ← Nat.cast_add_one] at small
  obtain ⟨⟨quiet, short⟩, weaker, sublinear⟩ := small
  obtain ⟨C⟩ := (polynomial three pos gap lt quiet short).exists_construction
  obtain ⟨c, secure⟩ := C.secure below
  obtain ⟨r₀, hard⟩ := eventually_atTop.1 (eventually_map.1 hard)
  -- The size `S`, about `n · 2 ^ m`, satisfies `S ^ c ≤ 2 ^ M`, and `M` is below both `n` and `n ^ ζ`.
  have room (c : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ m, m ^ (2 * (j + 1)) ≤ n →
      (2 ^ (m + Nat.clog 2 n)) ^ c ≤ 2 ^ 2 ^ (Nat.clog 2 n / (j + 1)) :=
    (eventually_clog (eventually_le_blocks j.succ_pos c)).mono fun n blocks m root =>
      (pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos (blocks m (root.trans (Nat.le_pow_clog one_lt_two n))))
  refine ⟨C.E, .intro (2 * (j + 1)) ?_⟩
  filter_upwards [C.correct, secure, room 8, room c, eventually_ge_atTop (2 ^ r₀),
    eventually_clog (eventually_blocks_le (j := j + 1) (x := 1) 1 0 (by rwa [Nat.cast_one, mul_one]) 2)]
    with n correct secure copies blocks large few m root
  have coins : 2 ^ 2 ^ (Nat.clog 2 n / (j + 1)) ≤ 2 ^ n := by
    have : 2 * 2 ^ (Nat.clog 2 n / (j + 1)) ≤ 2 ^ Nat.clog 2 n := Nat.cast_le.1 (by simpa using few : (_ : ℝ) ≤ _)
    have := Nat.pow_clog_lt_mul one_lt_two ((Nat.two_pow_pos r₀).trans_le large)
    exact Nat.pow_le_pow_right two_pos (by omega)
  have size := (Nat.le_pow_clog one_lt_two n).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ m))
  have enough := Nat.pow_le_pow_right two_pos (Nat.le_add_right m (Nat.clog 2 n))
  refine ⟨C.E.monotonic_correct.of_le (correct _ size (copies m root) ((copies m root).trans coins)) (Nat.two_pow_pos m) enough,
    C.E.monotonic_secure.of_le (secure _ size (blocks m root) ((blocks m root).trans coins) fun ρ low _ => ?_)
      (Nat.two_pow_pos m) enough⟩
  have rate : (polynomial three pos gap lt quiet short).noise ρ = ((2 ^ ρ : ℕ) : ℝ) ^ (-ν : ℝ) := by
    simp only [Tuning.noise, Tuning.y, polynomial]
    rw [rpow_neg (Nat.cast_nonneg _), two_pow_rpow, ← mul_pow, ← rpow_add two_pos, add_sub_cancel, one_div]
  refine rate ▸ (hard ρ ((Nat.pow_le_pow_iff_right one_lt_two).1 (large.trans low))).smaller
    ((blocks m root).trans (Nat.pow_le_pow_right two_pos (Nat.le_floor ?_)))
  rw [two_pow_rpow]
  exact (two_pow_div_le _ _).trans <| (pow_le_pow_left₀ (by positivity) (rpow_le_rpow_of_exponent_le one_le_two weaker.le) _).trans <|
    pow_le_pow_right₀ (one_le_rpow one_le_two ζ_pos.le) (Nat.clog_le_of_le_pow low)

end Homomorphic
