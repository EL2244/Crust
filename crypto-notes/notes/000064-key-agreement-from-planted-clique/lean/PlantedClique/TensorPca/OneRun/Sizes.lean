import PlantedClique.TensorPca.Signals

/-!
# The sizes and strengths of a run

The sizes and strengths of Section 14.1 are powers of `n`. This file names a few more numbers that the analysis needs,
and compares them.
-/

noncomputable section

namespace PlantedClique.Pca

open Filter

variable (k n : ℕ)

theorem eventually_neZero : ∀ᶠ n : ℕ in atTop, NeZero n := (eventually_ne_atTop 0).mono fun _ => .mk

theorem one_le_cast [NeZero n] : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (NeZero.pos n)

theorem inverse_pow_le [NeZero n] {i j : ℕ} (le : i ≤ j) : 1 / (n : ℝ) ^ j ≤ 1 / (n : ℝ) ^ i :=
  one_div_pow_le_one_div_pow_of_le (one_le_cast n) le

/-! ## Sizes -/

instance [NeZero n] : NeZero (side k n) := ⟨pow_ne_zero _ (NeZero.ne n)⟩

theorem cast_side : (side k n : ℝ) = (n : ℝ) ^ (30 * k ^ 2) := Nat.cast_pow _ _

theorem sqrt_side : √(side k n) = (n : ℝ) ^ (15 * k ^ 2) :=
  (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 (by rw [cast_side]; ring)

theorem turnCount_succ [NeZero k] : turnCount k + 1 = 90 * k ^ 2 :=
  Nat.sub_add_cancel (Nat.mul_pos (by norm_num) (pow_pos (NeZero.pos k) 2))

/-- A tensor has `M = n ^ T` entries, so Alice's first message is a square matrix. -/
theorem card_cells [NeZero k] : Fintype.card (Triple (side k n)) = n ^ (turnCount k + 1) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, side_pow_three (NeZero.pos k)]

/-- The number `√M`. -/
def sqrtM : ℝ := threshold (side k n) ^ 2

theorem sqrtM_pos [NeZero n] : 0 < sqrtM k n := pow_pos (threshold_pos _) 2

theorem sqrtM_eq : sqrtM k n = (n : ℝ) ^ (45 * k ^ 2) := by
  rw [sqrtM, threshold_sq_eq, sqrt_side]
  ring

/-- The lemmas on one node, which hold for any number of turns, write `√M` in this way. -/
theorem sqrt_rows [NeZero k] : √((n : ℝ) ^ (turnCount k + 1)) = sqrtM k n := by
  rw [sqrtM_eq, turnCount_succ, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  ring

/-- The threshold `M ^ (1/4)` is `n ^ (T / 4)`. -/
theorem threshold_side [NeZero k] : threshold (side k n) = √(√n) ^ (turnCount k + 1) := by
  refine (pow_left_inj₀ (by unfold threshold; positivity) (by positivity) two_ne_zero).1 ?_
  calc threshold (side k n) ^ 2 = ((√(√n) ^ 2) ^ 2) ^ (45 * k ^ 2) := by
        rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt n.cast_nonneg, ← sqrtM_eq, sqrtM]
    _ = _ := by rw [turnCount_succ]; ring

/-! ## Alice's filter and Bob's strength -/

/-- The first degree above `k` that Alice's filter does not remove. It is `k + D + 1`, where `D = 30 p`. -/
def cutoff : ℕ := k + 900 * k ^ 2 + 1

/-- The cutoff is so high that an error of `O(1 / n ^ cutoff)` is below `m⁻⁵`. -/
theorem beyond_cutoff_le (c : ℕ) : ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ^ cutoff k ≤ 1 / (side k n : ℝ) ^ 5 := by
  filter_upwards [eventually_gt_atTop c] with n large
  have : NeZero n := ⟨by omega⟩
  have one := one_le_cast n
  have high : 150 * k ^ 2 + 1 ≤ cutoff k := by rw [cutoff]; omega
  calc c / (n : ℝ) ^ cutoff k ≤ n / (n : ℝ) ^ (150 * k ^ 2 + 1) := by gcongr
    _ = _ := by rw [cast_side]; field_simp; ring

/-- The factor with which the degree `k` passes Alice's filter. It takes the place of the paper's `ω`. -/
def aliceGain : ℝ := filterGain k (900 * k ^ 2) (1 / (n : ℝ) ^ 4)

variable [NeZero n]

theorem aliceGain_pos : 0 < aliceGain k n :=
  have := one_le_cast n
  lt_of_lt_of_le (by positivity) (le_filterGain _ _ (by positivity))

theorem aliceGain_le_one : aliceGain k n ≤ 1 :=
  (filterGain_le _ _ (by positivity)).trans <|
    pow_le_one₀ (by positivity) (by simpa using inverse_pow_le n (Nat.zero_le 4))

theorem bobStrength_pos : 0 < bobStrength k n := by have := one_le_cast n; unfold bobStrength; positivity

theorem bobStrength_le_one : bobStrength k n ≤ 1 := by simpa [bobStrength] using inverse_pow_le n (Nat.zero_le (4 * k))

theorem kappa_pos : 0 < kappa k n := by have := one_le_cast n; unfold kappa; positivity

positivity_lemma sqrtM_pos aliceGain_pos bobStrength_pos kappa_pos

omit [NeZero n] in
theorem kappa_eq : kappa k n = (1 / (n : ℝ) ^ 4) ^ k * bobStrength k n ^ k := by rw [kappa, bobStrength]; ring

/-- The gain of the filter, times Bob's strength at each node, is at most `κ`. -/
theorem gains_le_kappa : aliceGain k n * bobStrength k n ^ k ≤ kappa k n := by
  grw [kappa_eq, aliceGain, filterGain_le _ _ (by positivity)]

/-- It is also at least a constant times `κ`. -/
theorem kappa_le_gains :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n], c * kappa k n ≤ aliceGain k n * bobStrength k n ^ k := by
  refine ⟨1 / 2 ^ ((k + 2) * (900 * k ^ 2)), by positivity, fun n _ => ?_⟩
  grw [kappa_eq, ← mul_assoc, one_div_mul_eq_div, le_filterGain _ _ (by positivity), aliceGain]

/-! ## Weak strengths -/

/-- The strength `r` lies between 0 and `ρ = n⁻⁴`, as Alice's always does. -/
structure Weak (n : ℕ) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  le : r ≤ 1 / (n : ℝ) ^ 4

variable {n} {r : ℝ}

theorem Weak.le_one (h : Weak n r) : r ≤ 1 := by simpa using h.le.trans (inverse_pow_le n (Nat.zero_le 4))

/-- At a weak strength, a power series decays like `1 / n ^ j` even if its coefficients grow like `n ^ (2 j)`. -/
theorem Weak.pow_le (h : Weak n r) {x : ℝ} (nonneg : 0 ≤ x) (le : x ≤ n ^ 2) (j : ℕ) :
    (x * r) ^ j ≤ 1 / (n : ℝ) ^ j := by
  have one := one_le_cast n
  have low := h.nonneg
  have high : r ≤ 1 / (n : ℝ) ^ 3 := h.le.trans (inverse_pow_le n (by norm_num))
  calc (x * r) ^ j ≤ (n ^ 2 * (1 / (n : ℝ) ^ 3)) ^ j := by gcongr
    _ = (1 / n) ^ j := by field_simp
    _ = _ := one_div_pow _ _

/-- The strength of Bob's reply is weak with a factor `n` to spare. -/
theorem weak_bob (hk : 2 ≤ k) : Weak n (n * (bobStrength k n / 3)) := by
  have one := one_le_cast n
  have small : bobStrength k n / 3 ≤ 1 / (n : ℝ) ^ 5 :=
    (div_le_self (by positivity) (by norm_num)).trans (inverse_pow_le n (by omega))
  exact ⟨by positivity, (mul_le_mul_of_nonneg_left small n.cast_nonneg).trans_eq (by field_simp)⟩

end PlantedClique.Pca
