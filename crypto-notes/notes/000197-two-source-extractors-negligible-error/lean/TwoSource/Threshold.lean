import TwoSource.Basic
import Shared.LinearAlgebra.Logb
import Shared.Cryptography.Levels

/-!
# Choosing the size parameter

The threshold lies between every power of `log n` and every power of `n`, and a root of it is a threshold with another
constant. So a fixed root of the min-entropy can serve as the size parameter `s`, which plays the part of the
paper's `λ`.
-/

noncomputable section

namespace TwoSource

open Filter Real

variable {C C' : ℝ} {n : ℕ}

theorem threshold_pos : 0 < threshold C n := rpow_pos_of_pos two_pos _

theorem threshold_rpow (z : ℝ) : threshold C n ^ z = threshold (C * z) n := by
  rw [threshold, threshold, ← rpow_mul zero_le_two, mul_right_comm]

theorem threshold_mono (h : C ≤ C') : threshold C n ≤ threshold C' n :=
  rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right h (sqrt_nonneg _))

theorem tendsto_logb_natCast : Tendsto (fun n : ℕ => logb 2 n) atTop atTop :=
  (tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop

theorem eventually_le_logb (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ logb 2 n := tendsto_logb_natCast.eventually_ge_atTop x

theorem logb_rpow_le_threshold (hC : 0 ≤ C) (hn : 2 ≤ n) : logb 2 n ^ C ≤ threshold C n := by
  have one : 1 ≤ logb 2 n := one_le_logb one_lt_two (by exact_mod_cast hn)
  have nonneg := logb_nonneg one_lt_two one
  rw [← two_rpow_mul_logb (by linarith)]
  refine rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left ?_ hC)
  exact (sqrt_mul_self nonneg).ge.trans
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_right (logb_two_le_self (by linarith)) nonneg))

theorem logb_le_threshold (hC : 1 ≤ C) (hn : 2 ≤ n) : logb 2 n ≤ threshold C n :=
  (rpow_one _).ge.trans ((logb_rpow_le_threshold zero_le_one hn).trans (threshold_mono hC))

/-- The threshold is `n ^ o(1)`. -/
theorem threshold_le_rpow (hC : 0 < C) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, threshold C n ≤ (n : ℝ) ^ δ := by
  obtain ⟨η, hη, rfl⟩ : ∃ η, 0 < η ∧ δ = C * η := ⟨δ / C, by positivity, by field_simp⟩
  have loglog := (isLittleO_logb_id_atTop (b := 2)).comp_tendsto tendsto_logb_natCast
  filter_upwards [loglog.def (sq_pos_of_pos hη), eventually_gt_atTop 0] with n small pos
  rw [← two_rpow_mul_logb (Nat.cast_pos.2 pos), mul_assoc]
  refine rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left ?_ hC.le)
  have nonneg := logb_two_natCast_nonneg n
  replace small : logb 2 (logb 2 n) ≤ η ^ 2 * logb 2 n :=
    (le_abs_self _).trans (by simpa [abs_of_nonneg nonneg] using small)
  exact (sqrt_le_left (mul_nonneg hη.le nonneg)).2 (by nlinarith)

theorem le_two_pow_of_logb_le {s : ℕ} (h : logb 2 n ≤ s) : n ≤ 2 ^ s := by
  have := le_rpow_of_logb_le one_lt_two h
  rw [rpow_natCast] at this
  exact_mod_cast this

/-- The size parameter `s` suits sources of `n` and `n'` bits. With `C = 1`, the lower bounds are those on `λ` in
Proposition 7.5. -/
structure Suits (C : ℝ) (s n n' : ℕ) : Prop where
  large : Large s
  first : n ≤ 2 ^ s
  second : n' ≤ 2 ^ s
  threshold_le : threshold C n' ≤ s
  le : s ≤ n'

/-- In the range of the main theorems, the `a`-th root of the min-entropy suits the sources, and exceeds `k ^ c`. -/
theorem root_suits (C₀ : ℝ) {a : ℕ} (ha : a ≠ 0) :
    ∃ (C c : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ n n' k : ℕ, n₀ ≤ n' → logb 2 n ^ C ≤ k → threshold C n' ≤ k → k ≤ n' →
      Suits C₀ (a.nthRoot k) n n' ∧ (k : ℝ) ^ c + 4 ≤ a.nthRoot k := by
  obtain ⟨C, one, hC⟩ : ∃ C, 1 ≤ C ∧ C₀ ≤ C := ⟨max 1 C₀, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_le_logb 1000000).and (eventually_ge_atTop 2))
  have pos : (0 : ℝ) < (2 * a : ℕ) := Nat.cast_pos.2 (by omega)
  refine ⟨C * (2 * a : ℕ), ((2 * a : ℕ) : ℝ)⁻¹, n₀, mul_pos (by linarith) pos, inv_pos.2 pos, ?_⟩
  intro n n' k hn' polylog above hk
  obtain ⟨long, two⟩ := hn₀ n' hn'
  -- Everything that the root has to exceed is at most `t = k ^ c`, and the root is about `t ^ 2`.
  rw [← threshold_rpow, ← le_rpow_inv_iff_of_pos threshold_pos.le k.cast_nonneg pos] at above
  rw [rpow_mul (logb_two_natCast_nonneg n),
    ← le_rpow_inv_iff_of_pos (rpow_nonneg (logb_two_natCast_nonneg n) _) k.cast_nonneg pos] at polylog
  have power := rpow_inv_natCast_pow (n := 2 * a) k.cast_nonneg (by omega)
  generalize (k : ℝ) ^ ((2 * a : ℕ) : ℝ)⁻¹ = t at *
  have second : logb 2 n' ≤ t := (logb_le_threshold one two).trans above
  have first : logb 2 n ≤ t := by
    rcases le_total (logb 2 n) 1 with h | h
    · linarith
    · exact (rpow_one _).ge.trans ((rpow_le_rpow_of_exponent_le h one).trans polylog)
  have root : t ^ 2 < a.nthRoot k + 1 := lt_of_pow_lt_pow_left₀ a (by positivity) (by
    rw [← pow_mul, power]
    exact_mod_cast Nat.lt_pow_nthRoot_add_one ha k)
  have gap : t + 4 ≤ a.nthRoot k := by nlinarith
  have fits (n : ℕ) (h : logb 2 n ≤ t) : n ≤ 2 ^ a.nthRoot k := le_two_pow_of_logb_le (by linarith)
  exact ⟨⟨show 1000000 ≤ a.nthRoot k by exact_mod_cast (by linarith : (1000000 : ℝ) ≤ a.nthRoot k),
    fits n first, fits n' second, by linarith [threshold_mono (n := n') hC],
    (Nat.le_self_pow ha _).trans ((Nat.pow_nthRoot_le (.inl ha)).trans hk)⟩, gap⟩

/-- Under the paper's conditions on `λ`, whose threshold has the constant 1, a fixed power of `λ` suits the sources. -/
theorem power_suits (C : ℕ) :
    ∃ a n₀ : ℕ, 0 < a ∧ ∀ n n' s : ℕ, n₀ ≤ n' → logb 2 n ≤ s → threshold 1 n' ≤ s → s ^ a ≤ n' →
      Suits C (s ^ a) n n' ∧ s + 4 ≤ s ^ a := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_le_logb 1000000).and (eventually_ge_atTop 2))
  refine ⟨C + 2, n₀, by omega, fun n n' s hn' first above below => ?_⟩
  obtain ⟨long, two⟩ := hn₀ n' hn'
  have second : logb 2 n' ≤ s := (logb_le_threshold le_rfl two).trans above
  have large : Large s := show 1000000 ≤ s by exact_mod_cast long.trans second
  have gap : s + 4 ≤ s ^ (C + 2) := by
    have := large.absorb 1 (C + 2) (by omega)
    have := large.pos
    rw [pow_one] at *
    omega
  have le : (s : ℝ) ≤ (s ^ (C + 2) : ℕ) := Nat.cast_le.2 (by omega)
  refine ⟨⟨large.pow _ (by omega), le_two_pow_of_logb_le (first.trans le), le_two_pow_of_logb_le (second.trans le), ?_,
    below⟩, gap⟩
  calc threshold C n' ≤ threshold (1 * (C + 2 : ℕ)) n' := threshold_mono (by push_cast; linarith)
    _ = threshold 1 n' ^ (C + 2) := by rw [← threshold_rpow, rpow_natCast]
    _ ≤ (s ^ (C + 2) : ℕ) := (pow_le_pow_left₀ threshold_pos.le above _).trans_eq (Nat.cast_pow _ _).symm

theorem error_le {x : ℝ} {s : ℕ} (h : x + 4 ≤ s) : (16 : ℝ) * 2⁻¹ ^ s ≤ 2 ^ (-x) :=
  calc (16 : ℝ) * 2⁻¹ ^ s = 2 ^ (-(s : ℝ) + (4 : ℕ)) := by
        rw [rpow_add_natCast two_ne_zero, rpow_neg zero_le_two, rpow_natCast, inv_pow]
        ring
    _ ≤ 2 ^ (-x) := rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)

/-- An error of `2 ^ (-k)`, with `k` at a threshold, is negligible. -/
theorem negligible_of_threshold {ε : ℕ → ℝ} (h : ∀ᶠ n in atTop, ε n = 2 ^ (-threshold 2 n)) :
    Cryptography.Negligible ε := Cryptography.negligible_def.2 fun c => by
  filter_upwards [h, eventually_le_logb c, eventually_ge_atTop 2] with n error large two
  have := logb_rpow_le_threshold zero_le_two two
  rw [rpow_two] at this
  rw [error, abs_of_pos (rpow_pos_of_pos two_pos _), ← rpow_natCast,
    ← two_rpow_mul_logb (x := n) (Nat.cast_pos.2 (by omega)), one_div, ← rpow_neg zero_le_two]
  exact rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [logb_two_natCast_nonneg n])

end TwoSource
