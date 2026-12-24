import NumberPartitioning.WorstCase.Differencing
import Shared.LinearAlgebra.Logb
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-!
# Choosing the sizes

The algorithm reads only the first `n ^ 5` entries of the list, where `n` is a small power of `N`. So its work may be any
fixed power of `n`. With `n = 2 ^ (4 L)`, Step 1 asks for a dimension `r = a L`, where the constant `a` grows with `m / L²`.
Differencing clears so many coordinates only if their length is about `L / 4 ^ a`. This is why `d` is exponentially small in
`c`.
-/

noncomputable section
namespace NumberPartitioning.WorstCase
open Filter Real

/-- The sizes for a modulus of `m` bits and a solver that takes `N₀` residues. -/
structure Sizes (m N₀ : ℕ) : Type where
  /-- The bound on modest coefficients, and on the number of sums in a combined element. -/
  D : ℕ
  /-- The dimension of the lattices. -/
  r : ℕ
  /-- The number of scales. -/
  s : ℕ
  /-- The number of rounds of differencing. -/
  L : ℕ
  /-- The length of a coordinate. -/
  b : ℕ
  /-- The number of further combined elements. -/
  n : ℕ
  n_eq : n = 2 ^ (4 * L)
  scales : (D ^ 8) ^ s ≤ n
  growth : 2 ^ m ≤ (D ^ (r - 7)) ^ s
  m_pos : 0 < m
  s_pos : 0 < s
  r_large : 7 ≤ r
  D_large : 52 * m * r ≤ D
  short : r * N₀ ≤ D
  D_small : 2 * D ^ 4 ≤ 2 ^ L
  invertible : 2 * D ^ 3 < 2 ^ m
  entries : 2 * D ^ 3 < 2 ^ b
  b_le : b ≤ L
  clears : r ≤ cleared L b L

namespace Sizes
variable {m N₀ : ℕ} (Z : Sizes m N₀)

theorem r_pos : 0 < Z.r := by have := Z.r_large; omega
theorem r_le : 52 * Z.r ≤ Z.D := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 52 Z.m_pos)).trans Z.D_large
theorem one_lt_D : 1 < Z.D := by have := Z.r_le; have := Z.r_large; omega
theorem D_pos : 0 < Z.D := one_pos.trans Z.one_lt_D
theorem n_pos : 0 < Z.n := Z.n_eq ▸ Nat.two_pow_pos _

/-- `n` is the largest of the sizes. -/
theorem le_n : 2 ≤ Z.n ∧ m ≤ Z.n ∧ N₀ ≤ Z.n ∧ Z.D ≤ Z.n ∧ Z.r ≤ Z.n ∧ Z.L ≤ Z.n ∧ Z.b ≤ Z.n := by
  have : 2 ^ Z.L ≤ Z.n := Z.n_eq ▸ Nat.pow_le_pow_right two_pos (by omega)
  have : Z.L < 2 ^ Z.L := Nat.lt_two_pow_self
  have : Z.D ≤ Z.D ^ 4 := Nat.le_self_pow (by norm_num) _
  have := (Nat.le_mul_of_pos_right _ Z.r_pos).trans Z.D_large
  have := (Nat.le_mul_of_pos_left _ Z.r_pos).trans Z.short
  have := Z.D_small; have := Z.r_le; have := Z.one_lt_D; have := Z.b_le
  omega

/-- The chance of a popular relation is well above the losses from too few usable elements and from an index drawn twice. -/
theorem success {u k N : ℕ} (hu : u ≤ Z.n) (hk : k ≤ Z.D) (hN : Z.n ^ 5 ≤ N) : 1 / (Z.D ^ 4 : ℕ) ≤
    (1 / 8 / (Z.r * (2 * (Z.D ^ 3 : ℕ) + 1)) - (8 ^ Z.L : ℕ) / Z.n - (Z.n * k * (u + u) : ℕ) ^ 2 / N : ℝ) := by
  have D_pos := Z.D_pos; have n_pos := Z.n_pos; have r_pos := Z.r_pos
  have loss {x y : ℕ} (hy : 0 < y) (h : x * (2 * Z.D ^ 4) ≤ y) : (x / y : ℝ) ≤ 1 / (Z.D ^ 4 : ℕ) / 2 := by
    rw [div_div, div_le_div_iff₀ (Nat.cast_pos.2 hy) (by positivity), one_mul, mul_comm _ (2 : ℝ)]
    exact_mod_cast h
  have few := loss n_pos (x := 8 ^ Z.L) <|
    (Nat.mul_le_mul_left _ Z.D_small).trans (by rw [Z.n_eq, pow_mul, ← mul_pow]; rfl)
  have twice := loss ((pow_pos n_pos 5).trans_le hN) (x := (Z.n * k * (u + u)) ^ 2) <|
    calc _ ≤ (Z.n * k * (Z.n + Z.n)) ^ 2 * (2 * Z.D ^ 4) := by gcongr
      _ = Z.n ^ 4 * ((2 * k) ^ 2 * (2 * Z.D ^ 4) * 1) := by ring
      _ ≤ Z.n ^ 4 * ((2 ^ Z.L) ^ 2 * 2 ^ Z.L * 2 ^ Z.L) := Nat.mul_le_mul_left _ <| Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.pow_le_pow_left ((Nat.mul_le_mul_left 2 (hk.trans (Nat.le_self_pow (by norm_num) _))).trans Z.D_small) 2)
          Z.D_small) Nat.one_le_two_pow
      _ = Z.n ^ 5 := by rw [Z.n_eq]; ring
      _ ≤ N := hN
  have popular : 2 * (1 / (Z.D ^ 4 : ℕ)) ≤ (1 / 8 / (Z.r * (2 * (Z.D ^ 3 : ℕ) + 1)) : ℝ) := by
    have cube := Nat.le_mul_of_pos_right Z.r (pow_pos D_pos 3)
    have fourth := Nat.mul_le_mul_right (Z.D ^ 3) Z.r_le
    rw [div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by linarith : 2 * (8 * (Z.r * (2 * Z.D ^ 3 + 1))) ≤ 1 * Z.D ^ 4)
  rw [Nat.cast_pow] at twice
  linarith

end Sizes

/-- The sizes for `D = 2 ^ δ`, with `s = 4 ^ a` scales and dimension `a L`. -/
theorem exists_sizes_of_length {a s : ℕ} (ha : 0 < a) (hs : s = 4 ^ a) (k : ℕ) : ∀ᶠ δ : ℕ in atTop, ∀ m N₀ : ℕ,
    δ ^ 2 ≤ m → m ≤ a * (δ * s) ^ 2 → N₀ ^ 2 ≤ 2 ^ δ →
      ∃ Z : Sizes m N₀, Z.D = 2 ^ δ ∧ Z.r = a * (4 * δ * s) ∧ Z.n = 2 ^ (4 * (4 * δ * s)) ∧ (Z.r + m) ^ k ≤ Z.n := by
  have small (p : ℕ → ℕ) (hp : Shared.PolyBounded p) : ∀ᶠ δ : ℕ in atTop, p δ ≤ 2 ^ δ := by growth
  filter_upwards [eventually_ge_atTop 4, small (fun δ => 52 * (a * (δ * s) ^ 2) * (a * (4 * δ * s))) (by fun_prop),
    small (fun δ => (a * (4 * δ * s)) ^ 2) (by fun_prop),
    small (fun δ => (a * (4 * δ * s) + a * (δ * s) ^ 2) ^ k) (by fun_prop)]
    with δ hδ D_large r_small cost m N₀ lower upper short
  have δs : δ * 4 ≤ δ * s := Nat.mul_le_mul_left _ (hs ▸ Nat.le_self_pow ha.ne' 4)
  have aδs : δ * s ≤ a * (δ * s) := Nat.le_mul_of_pos_left _ ha
  have power {i j : ℕ} (le : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos le
  have twice {i j : ℕ} (lt : δ * i + 1 < j) : 2 * (2 ^ δ) ^ i < 2 ^ j := by
    rw [← pow_mul, ← pow_succ']; exact Nat.pow_lt_pow_right one_lt_two lt
  refine ⟨{
    D := 2 ^ δ, r := a * (4 * δ * s), s, L := 4 * δ * s, b := 4 * δ, n := 2 ^ (4 * (4 * δ * s)), n_eq := rfl
    scales := by rw [← pow_mul, ← pow_mul]; exact power (by linarith)
    growth := by
      rw [← pow_mul, ← pow_mul]
      exact power <| calc m ≤ δ * (a * (δ * s) * s) := by linarith
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_sub_of_add_le (by linarith)))
    m_pos := lt_of_lt_of_le (by positivity) lower
    s_pos := by rw [hs]; positivity
    r_large := by linarith
    D_large := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ upper)).trans D_large
    short := (Nat.pow_le_pow_iff_left two_ne_zero).1 (by rw [mul_pow, sq (2 ^ δ)]; exact Nat.mul_le_mul r_small short)
    D_small := (twice (by linarith)).le
    invertible := twice (by linarith [Nat.mul_le_mul_left δ hδ])
    entries := twice (by omega)
    b_le := by linarith
    clears := le_cleared (by omega) (by rw [hs]) }, rfl, rfl, rfl, ?_⟩
  exact (Nat.pow_le_pow_left (Nat.add_le_add_left upper _) k).trans (cost.trans (power (by linarith)))

/-- **The choice of `d`.** There are sizes with `n ^ e ≤ N`, for which `D = 2 ^ (ε r)` with a constant `ε > 0`, the dimension
tends to infinity, and every polynomial in `r` and `m` is eventually below `n`. -/
theorem exists_sizes (c : ℝ) {e : ℕ} (he : 0 < e) : ∃ d ε : ℝ, 0 < d ∧ 0 < ε ∧ ∀ k r₀ : ℕ, ∀ᶠ N : ℕ in atTop, ∀ m N₀ : ℕ,
    logb 2 N ^ 2 ≤ m → m ≤ c * logb 2 N ^ 2 → N₀ ≤ (N : ℝ) ^ d →
      ∃ Z : Sizes m N₀, Z.n ^ e ≤ N ∧ (2 : ℝ) ^ (ε * Z.r) = Z.D ∧ r₀ ≤ Z.r ∧ (Z.r + m) ^ k ≤ Z.n := by
  obtain ⟨a, large⟩ := exists_nat_gt (max 0 (c * (32 * e) ^ 2))
  have ha : 0 < a := Nat.cast_pos.1 ((le_max_left _ _).trans_lt large)
  obtain ⟨s, hs, s_pos⟩ : ∃ s : ℕ, s = 4 ^ a ∧ 0 < s := ⟨_, rfl, by positivity⟩
  obtain ⟨w, hw, w_pos⟩ : ∃ w : ℕ, w = 16 * s * e ∧ 0 < w := ⟨_, rfl, by positivity⟩
  refine ⟨1 / (4 * w), 1 / (4 * a * s), by positivity, by positivity, fun k r₀ => ?_⟩
  obtain ⟨δ₀, sizes⟩ := eventually_atTop.1 (exists_sizes_of_length ha hs k)
  filter_upwards [eventually_ge_atTop (2 ^ ((δ₀ + r₀ + 1) * w))] with N hN m N₀ lower upper short
  have N_pos : 0 < N := (Nat.two_pow_pos _).trans_le hN
  -- We take `δ = ⌊log N / w⌋`.
  obtain ⟨δ, hδ, below, above⟩ : ∃ δ, δ₀ + r₀ + 1 ≤ δ ∧ w * δ ≤ Nat.log 2 N ∧ Nat.log 2 N < w * (δ + 1) :=
    ⟨Nat.log 2 N / w, (Nat.le_div_iff_mul_le w_pos).2 (Nat.le_log_of_pow_le one_lt_two hN), Nat.mul_div_le _ _,
      Nat.lt_mul_div_succ _ w_pos⟩
  have log_ge : δ ≤ logb 2 N := (Nat.cast_le.2 ((Nat.le_mul_of_pos_left δ w_pos).trans below)).trans (natLog_two_le_logb N)
  have log_le : logb 2 N ≤ 2 * w * δ := (logb_lt_natLog_two_add_one N).le.trans <| by
    exact_mod_cast (by linarith [Nat.mul_le_mul_left w (show 1 ≤ δ by omega)] : Nat.log 2 N + 1 ≤ 2 * w * δ)
  have m_ge : (δ : ℝ) ^ 2 ≤ m := (pow_le_pow_left₀ δ.cast_nonneg log_ge 2).trans lower
  have m_le : (m : ℝ) ≤ a * (δ * s) ^ 2 :=
    calc _ ≤ a / (32 * e) ^ 2 * (2 * w * δ : ℝ) ^ 2 := upper.trans <| mul_le_mul
          ((le_div_iff₀ (by positivity)).2 ((le_max_right _ _).trans large.le))
          (pow_le_pow_left₀ (δ.cast_nonneg.trans log_ge) log_le 2) (sq_nonneg _) (by positivity)
      _ = _ := by rw [hw]; push_cast; field_simp; ring
  have N₀_le : (N₀ : ℝ) ^ 2 ≤ 2 ^ δ :=
    calc _ ≤ ((N : ℝ) ^ (1 / (4 * w) : ℝ)) ^ 2 := pow_le_pow_left₀ N₀.cast_nonneg short 2
      _ = 2 ^ (logb 2 N * (1 / (4 * w)) * (2 : ℕ)) := by
          rw [rpow_mul zero_le_two, rpow_mul zero_le_two, two_rpow_logb (Nat.cast_pos.2 N_pos), rpow_natCast]
      _ ≤ 2 ^ (2 * w * δ * (1 / (4 * w)) * (2 : ℕ) : ℝ) := rpow_le_rpow_of_exponent_le one_le_two (by gcongr)
      _ = _ := by rw [← rpow_natCast]; congr 1; push_cast; field_simp; ring
  obtain ⟨Z, hD, hr, hn, cost⟩ :=
    sizes δ (by omega) m N₀ (by exact_mod_cast m_ge) (by exact_mod_cast m_le) (by exact_mod_cast N₀_le)
  refine ⟨Z, ?_, ?_, ?_, cost⟩
  · rw [hn, ← pow_mul]
    exact Nat.pow_le_of_le_log N_pos.ne' (le_of_eq_of_le (by rw [hw]; ring) below)
  · rw [hD, hr, Nat.cast_pow, ← rpow_natCast]
    push_cast
    congr 1
    field_simp
  · rw [hr]
    exact (by omega : r₀ ≤ 4 * δ).trans ((Nat.le_mul_of_pos_right _ s_pos).trans (Nat.le_mul_of_pos_left _ ha))

/-! ## The bounds in terms of `N` -/

theorem le_fifth_root {x N : ℕ} (h : x ^ 5 ≤ N) : (x : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by
  rw [one_div, le_rpow_inv_iff_of_pos x.cast_nonneg N.cast_nonneg (by norm_num)]
  exact_mod_cast h

theorem inv_two_pow_le {m N : ℕ} (hN : 1 ≤ N) (hm : 0 < m) (large : logb 2 N ^ 2 ≤ m) : (1 / 2 ^ m : ℝ) ≤ 1 / N := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  exact one_div_le_one_div_of_le pos ((logb_le_iff_le_pow one_lt_two pos).1 (by linarith [sq_nonneg (logb 2 N - 1)]))

end NumberPartitioning.WorstCase
