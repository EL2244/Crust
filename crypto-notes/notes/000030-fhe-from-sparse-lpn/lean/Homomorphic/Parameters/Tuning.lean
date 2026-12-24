import Homomorphic.Gate.Gate
import Homomorphic.Paths.WeightReduction

/-!
# The parameters (equation (8.1))

Theorems 3.1 and 10.1 use the same construction, and differ only in the number `M = R` of blocks and copies and in the margin by
which the noise rate is below `n ^ (-μ)`. Dimensions are powers of two, and everything is written in terms of their logarithms: `r` for
the security parameter, and `ρ` for the dimension of a stage.
-/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Filter Real

/-- A choice of the parameters that leaves enough margin. -/
structure Tuning where
  k : ℕ
  μ : ℚ
  /-- The number of blocks, and of copies, for the security parameter `2 ^ r`. -/
  M : ℕ → ℕ
  /-- In the dimension `n = 2 ^ ρ` the assumption has the noise rate `1 / (n ^ μ * margin ρ)`. -/
  margin : ℕ → ℝ
  three_le : 3 ≤ k
  μ_pos : 0 < μ
  μ_lt_one : μ < 1
  M_pos : ∀ᶠ r in atTop, 1 ≤ M r
  /-- A key is much shorter than `n ^ b`. -/
  M_small : ∀ᶠ r in atTop, 4 * M r ≤ ((2 : ℝ) ^ (sampleExponent k μ - 1)) ^ r
  margin_mono : Monotone margin
  /-- The noise rate is at least `1 / n`. -/
  margin_small : ∀ᶠ ρ in atTop, ((2 : ℝ) ^ (μ : ℝ)) ^ ρ * margin ρ ≤ 2 ^ ρ
  /-- The margin pays for all the changes of key in a copy of `W`. -/
  margin_changes : ∀ C : ℝ, ∀ᶠ r : ℕ in atTop, C * (M r ^ 3 * r ^ 9) ≤ margin r
  /-- It also pays for the multiplications. -/
  margin_products : ∀ C : ℝ, ∀ᶠ r : ℕ in atTop, C * (M r ^ 4 * r ^ 6) ≤ margin r
  M_time : PTime enc fun n => M (Nat.clog 2 n)
  noise_time : PTime enc fun n => ⌊((2 : ℝ) ^ (μ : ℝ)) ^ Nat.clog 2 n * margin (Nat.clog 2 n)⌋₊

namespace Tuning
variable (T : Tuning)

/-- The number `2 ^ μ`. In the dimension `n = 2 ^ ρ` we have `n ^ μ = y ^ ρ`. -/
def y : ℝ := 2 ^ (T.μ : ℝ)

/-- The noise rate of the assumption in the dimension `2 ^ ρ`. -/
def noise (ρ : ℕ) : ℝ := 1 / (T.y ^ ρ * T.margin ρ)

/-- A table of dimension `2 ^ ρ`. Its noise rate is that of the assumption, rounded up to a power of two. -/
def shape (r ρ : ℕ) : Shape where
  k := T.k
  M := T.M r
  n := 2 ^ ρ
  m := rowCount T.k T.μ (2 ^ ρ)
  ℓ := weightBound T.μ (2 ^ ρ)
  τ := Nat.log 2 ⌊T.y ^ ρ * T.margin ρ⌋₊

/-- The number of changes of key in a gate, about `log n + (9 / μ) log log n`. -/
def I (r : ℕ) : ℕ := r + ⌈9 / (T.μ : ℝ)⌉₊ * Nat.clog 2 r

/-- The dimension starts at `n · 2 ^ I = Õ(n²)`, and each stage halves it. -/
def stage (r i : ℕ) : Shape := T.shape r (r + (T.I r - i))

theorem stage_last (r : ℕ) : T.stage r (T.I r) = T.shape r r := by simp [stage]

theorem one_le_y : 1 ≤ T.y := one_le_base T.μ_pos

theorem y_lt_two : T.y < 2 := base_lt_two T.μ_lt_one

/-- The largest dimension is below `n³`. -/
theorem few_stages : ∀ᶠ r in atTop, T.I r + 3 ≤ 2 * r := by
  have small (A : ℕ) : ∀ᶠ r : ℕ in atTop, A * Nat.clog 2 r + 3 ≤ r := by growth
  exact (small ⌈9 / (T.μ : ℝ)⌉₊).mono fun r _ => by unfold I; omega

/-- The largest dimension `N` satisfies `N ^ μ ≥ n ^ (2 μ) log⁹ n`. -/
theorem top_large (r : ℕ) : (T.y ^ r) ^ 2 * r ^ 9 ≤ T.y ^ (r + T.I r) := by
  have := T.one_le_y
  have step : (2 : ℝ) ^ 9 ≤ T.y ^ ⌈9 / (T.μ : ℝ)⌉₊ := by
    rw [y, ← rpow_natCast, ← rpow_natCast, ← rpow_mul zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two ((div_le_iff₀' (by exact_mod_cast T.μ_pos)).1 (by simpa using Nat.le_ceil _))
  have fits : (r : ℝ) ≤ 2 ^ Nat.clog 2 r := by exact_mod_cast Nat.le_pow_clog one_lt_two r
  calc _ ≤ (T.y ^ r) ^ 2 * (2 ^ 9) ^ Nat.clog 2 r := by rw [pow_right_comm 2]; gcongr
    _ ≤ (T.y ^ r) ^ 2 * (T.y ^ ⌈9 / (T.μ : ℝ)⌉₊) ^ Nat.clog 2 r := by gcongr
    _ = _ := by unfold I; ring

theorem margin_large : ∀ᶠ r in atTop, 32 ≤ T.margin r := by
  filter_upwards [T.margin_changes 32, T.M_pos, eventually_ge_atTop 1] with r large hM hr
  have : (1 : ℝ) ≤ T.M r ^ 3 * r ^ 9 := by exact_mod_cast Nat.mul_pos (Nat.pow_pos hM) (Nat.pow_pos hr)
  linarith

/-- Rounding raises the noise rate by less than a factor of 2. -/
theorem rate : ∀ᶠ ρ in atTop, ∀ r,
    0 ≤ T.noise ρ ∧ T.noise ρ ≤ (T.shape r ρ).η ∧ (T.shape r ρ).η ≤ 2 * T.noise ρ ∧ T.noise ρ ≤ 1 / 32 := by
  filter_upwards [T.margin_large] with ρ large r
  have big : 32 ≤ T.y ^ ρ * T.margin ρ := by nlinarith [one_le_pow₀ (n := ρ) T.one_le_y]
  simp only [noise, shape, Shape.η]
  generalize T.y ^ ρ * T.margin ρ = x at big
  have pos : 0 < x := by linarith
  have below : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ := by exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.2 (by linarith)).ne'
  have above : (⌊x⌋₊ : ℝ) + 1 ≤ 2 ^ Nat.log 2 ⌊x⌋₊ * 2 := by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two ⌊x⌋₊
  refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) (below.trans (Nat.floor_le pos.le)), ?_,
    one_div_le_one_div_of_le (by norm_num) big⟩
  rw [mul_one_div, div_le_div_iff₀ (by positivity) pos]
  linarith [Nat.lt_floor_add_one x]

/-! ## The parameters are computed in polynomial time -/

variable {α : Type} {e : α → Tree} {n : α → ℕ}

theorem ptime_I (hn : PTime e n) : PTime e fun a => T.I (Nat.clog 2 (n a)) := by unfold I; ptime

theorem ptime_stage (hn : PTime e n) : PTime (ext e fun _ => ℕ) fun p => T.stage (Nat.clog 2 (n p.1)) p.2 := by
  have := T.ptime_I hn
  have dimension : PTime (ext e fun _ => ℕ) fun p => 2 ^ (Nat.clog 2 (n p.1) + (T.I (Nat.clog 2 (n p.1)) - p.2)) := by
    refine .powNat (.const 2) (by ptime) ((pbound_two_pow_clog hn.weaken).two_pow_of_le_mul (2 + ⌈9 / (T.μ : ℝ)⌉₊) fun p => ?_)
    generalize Nat.clog 2 (n p.1) = r
    have := Nat.mul_le_mul_left ⌈9 / (T.μ : ℝ)⌉₊ (Nat.clog_le_of_le_pow r.lt_two_pow_self.le)
    rw [add_mul, I]
    omega
  refine PTree.node (PTime.const T.k) (.node (T.M_time.pull _ hn.weaken) (.node dimension
    (.node (ptime_rowCount T.three_le T.μ_lt_one dimension) (.node (ptime_weightBound T.μ_pos dimension) ?_))))
  have rate := PTime.log (.const 2) (T.noise_time.pull _ dimension)
  simp only [Nat.clog_pow 2 _ one_lt_two] at rate
  exact rate

end Tuning
end Homomorphic
