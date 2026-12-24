import Homomorphic.Sizes

/-! # Leveled fully homomorphic encryption from sparse LPN (Theorem 3.1) -/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Filter Real Shared

/-- The parameters of Theorem 3.1: `log² n` blocks and copies, and a margin of `log¹⁶ n`. The changes of key use up fifteen of the
logarithms, and the multiplications fourteen. The last one absorbs the constants. -/
def logarithmic {k : ℕ} {μ : ℚ} (three : 3 ≤ k) (pos : 0 < μ) (lt : μ < 1) : Tuning where
  k := k
  μ := μ
  M r := r ^ 2
  margin ρ := ρ ^ 16
  three_le := three
  μ_pos := pos
  μ_lt_one := lt
  M_pos := (eventually_gt_atTop 0).mono fun _ => Nat.pow_pos
  M_small := by simpa using eventually_poly_le (one_lt_rpow one_lt_two (sub_pos.2 (one_lt_sampleExponent three lt))) 4 2
  margin_mono _ _ le := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 le) _
  margin_small := (eventually_mul_pow_le (by positivity) (base_lt_two lt) 1 16).mono fun _ h => by linarith
  margin_changes C := by growth
  margin_products C := by growth
  M_time := by ptime
  noise_time :=
    (ptime_floor_rpow (c := fun n => Nat.clog 2 n ^ 16) (n := fun n => 2 ^ Nat.clog 2 n) pos.le (by ptime) (by ptime)).congr
      fun n => by rw [two_pow_rpow, Nat.cast_pow, mul_comm]

/-- The construction with these parameters. -/
theorem reduction : Reduction := by
  intro k μ three pos lt b Hard
  obtain ⟨C⟩ := (logarithmic three pos lt).exists_construction
  -- With `log² n` blocks and copies, `2 ^ M` exceeds every polynomial.
  have room (a c : ℕ) : ∀ᶠ n : ℕ in atTop, (n ^ a) ^ c ≤ 2 ^ Nat.clog 2 n ^ 2 ∧ (n ^ a) ^ c ≤ 2 ^ n := by growth
  refine ⟨C.E, C.hasSizes (PolyBounded.id.pow 2), fun a => ?_, fun σ below => ?_⟩
  · filter_upwards [C.correct, room (a + 1) 8, eventually_gt_atTop 0] with n correct ⟨copies, coins⟩ n_pos
    exact C.E.monotonic_correct.of_le (correct _ (Nat.le_self_pow a.succ_ne_zero n) copies coins) (Nat.pow_pos n_pos)
      (Nat.pow_le_pow_right n_pos a.le_succ)
  obtain ⟨c, secure⟩ := C.secure below
  refine ⟨c, fun a => ?_⟩
  filter_upwards [secure, room (a + 1) c, eventually_gt_atTop 0] with n secure ⟨blocks, coins⟩ n_pos hard
  rw [← Nat.cast_pow]
  refine C.E.monotonic_secure.of_le (secure _ (Nat.le_self_pow a.succ_ne_zero n) blocks coins fun ρ low high => ?_) (Nat.pow_pos n_pos)
    (Nat.pow_le_pow_right n_pos a.le_succ)
  have rate : (logarithmic three pos lt).noise ρ = ((2 ^ ρ : ℕ) : ℝ) ^ (-μ : ℝ) / logb 2 (2 ^ ρ : ℕ) ^ 16 := by
    rw [rpow_neg (Nat.cast_nonneg _), two_pow_rpow, logb_two_pow, inv_eq_one_div, div_div]
    rfl
  rw [rate, ← pow_mul]
  exact hard ρ low high

/-- **Theorem 3.1.** -/
theorem main_theorem : MainTheorem := by
  intro k μ three pos lt b ⟨σ, below, hard⟩
  obtain ⟨E, sizes, correct, reduces⟩ := reduction k μ three pos lt
  refine ⟨E, fun a => ?_, sizes⟩
  obtain ⟨c, secure⟩ := reduces σ below
  obtain ⟨r₀, hard⟩ := eventually_atTop.1 (eventually_map.1 (hard ((a + 1) * c)))
  filter_upwards [correct a, secure a, eventually_ge_atTop (2 ^ r₀)] with n correct secure large
  refine ⟨correct, ?_⟩
  rw [Nat.cast_pow]
  exact secure fun r low _ => (hard r ((Nat.pow_le_pow_iff_right one_lt_two).1 (large.trans low))).smaller (Nat.pow_le_pow_left low _)

theorem running_example : RunningExample := by
  have b : sampleExponent 3 (1 / 5) = 1.4 := by norm_num [sampleExponent]
  have μ : ((1 / 5 : ℚ) : ℝ) = 0.2 := by norm_num
  simpa only [RunningExample, b, μ, show (2 * 1.4 : ℝ) = 2.8 by norm_num] using
    main_theorem 3 (1 / 5) le_rfl (by norm_num) (by norm_num)

end Homomorphic
