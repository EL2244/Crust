import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-! # The numbers in Theorem 12.4, and their size for the parameters of Lemma 12.5 -/

noncomputable section

namespace ConstantDepthEncryption

open Filter

/-- A bound on the probability that a given gate is affected by a given set of `k` planted symbols. -/
def gateBound (M s d D k : ℕ) : ℝ := (10 * D) ^ (d * k) * (s / 2 ^ D + (2 ^ k * D / M) ^ k)

/-- The quantity `Δ` of Theorem 12.4, the maximum over `t ≤ k ≤ 2 t - 2`. That range is not empty if `t ≥ 2`. -/
def maxGateBound (M s d D t : ℕ) : ℝ := ⨆ k : Finset.Icc t (2 * t - 2), gateBound M s d D k

/-- The bound `ε = 16 ^ t s m Δ` of Theorem 12.4. -/
def plantedError (M s m d D t : ℕ) : ℝ := 16 ^ t * s * m * maxGateBound M s d D t

variable {M s d D k t : ℕ}

theorem gateBound_nonneg : 0 ≤ gateBound M s d D k := by unfold gateBound; positivity

theorem maxGateBound_nonneg : 0 ≤ maxGateBound M s d D t := Real.iSup_nonneg fun _ => gateBound_nonneg

theorem gateBound_le_max (many : t ≤ k) (few : k ≤ 2 * t - 2) : gateBound M s d D k ≤ maxGateBound M s d D t :=
  le_ciSup (f := fun k : Finset.Icc t (2 * t - 2) => gateBound M s d D k) (Finite.bddAbove_range _)
    ⟨k, Finset.mem_Icc.2 ⟨many, few⟩⟩

/-- Measure everything in powers of `N = 2 ^ t`. With `N⁸` positions, and decision trees so deep that `2 ^ D = N ^ (5 t)`, both
terms of the bound are at most `1 / N ^ (2 t)`. -/
private theorem gateBound_le_of_powers {N : ℝ} (one : 1 ≤ N) (many : t ≤ k) (few : k ≤ 2 * t) (positions : N ^ 8 ≤ M)
    (deep : 2 ^ D = N ^ (5 * t)) (size : s ≤ N ^ t) (settings : 2 ^ k ≤ N ^ 2) (D_pos : 1 ≤ D)
    (large : (10 * D) ^ d * D ≤ N) : gateBound M s d D k ≤ 2 / N ^ (2 * t) := by
  have N_pos : 0 < N := one_pos.trans_le one
  have free : (10 * D) ^ d ≤ N := (le_mul_of_one_le_right (by positivity) (by exact_mod_cast D_pos)).trans large
  calc gateBound M s d D k
      = ((10 * D) ^ d) ^ k * s / 2 ^ D + ((10 * D) ^ d * D * 2 ^ k / M) ^ k := by
        rw [gateBound, pow_mul, mul_add, ← mul_pow]
        congr 1 <;> ring_nf
    _ ≤ N ^ k * N ^ t / 2 ^ D + (N * N ^ 2 / N ^ 8) ^ k := by gcongr
    _ ≤ N ^ (2 * t) * N ^ t / 2 ^ D + (N * N ^ 2 / N ^ 8) ^ k := by gcongr
    _ = 1 / N ^ (2 * t) + 1 / N ^ (5 * k) := by
        rw [deep, pow_mul' N 5 t, pow_mul' N 2, pow_mul N 5, ← one_div_pow (N ^ 5)]
        congr 1 <;> field_simp
    _ ≤ 1 / N ^ (2 * t) + 1 / N ^ (2 * t) := by gcongr; omega
    _ = _ := by ring

/-- With `M ≥ 2 ^ (8 t)` positions and decision trees of depth `5 t²`, we have `Δ ≤ 2 / 2 ^ (2 t²)`. -/
theorem maxGateBound_le (positions : (2 ^ t) ^ 8 ≤ M) (size : s ≤ (2 ^ t) ^ t) (pos : 0 < t)
    (large : (10 * (5 * t ^ 2)) ^ d * (5 * t ^ 2) ≤ 2 ^ t) : maxGateBound M s d (5 * t ^ 2) t ≤ 2 / (2 ^ t) ^ (2 * t) := by
  refine Real.iSup_le (fun ⟨k, mem⟩ => ?_) (by positivity)
  obtain ⟨many, few⟩ := Finset.mem_Icc.1 mem
  have settings : 2 ^ k ≤ (2 ^ t) ^ 2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
  exact gateBound_le_of_powers (one_le_pow₀ one_le_two) many (few.trans (Nat.sub_le ..)) (by exact_mod_cast positions)
    (by ring) (by exact_mod_cast size) (by exact_mod_cast settings) (Nat.succ_le_of_lt (by positivity))
    (by exact_mod_cast large)

/-- For `t = (log M) / 8`, the number `2 ^ t²` outgrows every polynomial in `M`. -/
theorem eventually_le_two_pow_sq {f : ℕ → ℕ} (polynomial : Shared.PolyBounded f) :
    ∀ᶠ M in atTop, f M ≤ (2 ^ (Nat.log 2 M / 8)) ^ (Nat.log 2 M / 8) := by
  obtain ⟨c, bound⟩ := Shared.polyBounded_iff_eventually.1 polynomial
  have grows : ∀ᶠ M in atTop, 16 * c < Nat.log 2 M / 8 := by growth
  filter_upwards [bound, grows] with M bound large
  have : M ≤ (2 ^ (Nat.log 2 M / 8)) ^ 16 := pow_mul 2 _ 16 ▸ (Nat.lt_pow_of_log_lt one_lt_two (by omega)).le
  calc f M ≤ ((2 ^ (Nat.log 2 M / 8)) ^ 16) ^ c := bound.trans (Nat.pow_le_pow_left this c)
    _ ≤ _ := by rw [← pow_mul _ 16]; exact Nat.pow_le_pow_right (Nat.two_pow_pos _) large.le

/-- **Lemma 12.5.** Theorem 12.4 applies with `t = ⌊(log M) / 8⌋` and `D = 5 t²`, and gives `ε ≤ 1 / M ^ c`. -/
theorem plantedError_negligible (d c : ℕ) : ∀ᶠ M : ℕ in atTop, ∀ t, t = Nat.log 2 M / 8 →
    2 ≤ t ∧ 2 * t ≤ Nat.log 2 M / 4 ∧ ∀ s ≤ M ^ c, ∀ m ≤ M ^ c, plantedError M s m d (5 * t ^ 2) t ≤ 1 / M ^ c := by
  have grows : Tendsto (fun M => Nat.log 2 M / 8) atTop atTop := by growth
  have large : ∀ᶠ t : ℕ in atTop, (10 * (5 * t ^ 2)) ^ d * (5 * t ^ 2) ≤ 2 ^ t := by growth
  filter_upwards [grows.eventually_ge_atTop 2, grows.eventually large, eventually_gt_atTop 0,
    eventually_le_two_pow_sq (f := fun M => M ^ c) (by fun_prop),
    eventually_le_two_pow_sq (f := fun M => M * M ^ c * M ^ c * 2 * M ^ c) (by fun_prop)] with M two large pos size small t ht
  rw [← ht] at two large size small
  have positions : (2 ^ t) ^ 8 ≤ M := by rw [← pow_mul]; exact Nat.pow_le_of_le_log pos.ne' (by omega)
  refine ⟨two, by omega, fun s hs m hm => ?_⟩
  have sets : 16 ^ t ≤ M := le_trans (by rw [← pow_mul, mul_comm, pow_mul]; gcongr; norm_num) positions
  have small := small.trans (Nat.pow_le_pow_right (Nat.two_pow_pos t) (by omega : t ≤ 2 * t))
  calc _ ≤ (M * M ^ c * M ^ c * (2 / (2 ^ t) ^ (2 * t)) : ℝ) := by
        have := maxGateBound_nonneg (M := M) (s := s) (d := d) (D := 5 * t ^ 2) (t := t)
        unfold plantedError
        gcongr
        exacts [by exact_mod_cast sets, by exact_mod_cast hs, by exact_mod_cast hm,
          maxGateBound_le positions (hs.trans size) (by omega) large]
    _ ≤ _ := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast small

end ConstantDepthEncryption
