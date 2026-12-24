import Mathlib

/-!
# The choice of the constants (Step 7 of Lemma 12.7)

The error `η` of one merge is doubly exponentially small in the radius of the patches, while their sizes are only
exponential. So we first choose the radius to make `η` negligible. That fixes the local factor `θ < 1`, however close to
1 it may be, and we then truncate at a small enough constant fraction of the patches.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Filter Topology

/-- Doubly exponential decay beats exponential growth. -/
theorem tendsto_pow_mul_tower {B z : ℝ} (hB : 0 ≤ B) (z_nonneg : 0 ≤ z) (z_lt : z < 1) :
    Tendsto (fun n : ℕ => B ^ n * z ^ 4 ^ n) atTop (𝓝 0) := by
  have slower : Tendsto (fun n : ℕ => B * z ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one z_nonneg z_lt).const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds slower (.of_forall fun n => by positivity) ?_
  filter_upwards [slower.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with n small pos
  have square : n * n ≤ 4 ^ n :=
    (Nat.mul_le_mul n.lt_two_pow_self.le n.lt_two_pow_self.le).trans_eq (mul_pow 2 2 n).symm
  calc B ^ n * z ^ 4 ^ n ≤ B ^ n * z ^ (n * n) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one z_nonneg z_lt.le square) (by positivity)
    _ = (B * z ^ n) ^ n := by rw [mul_pow, pow_mul]
    _ ≤ B * z ^ n := pow_le_of_le_one (by positivity) small.le pos.ne'

/-- A sum of two exponentially small terms is exponentially small. -/
theorem exists_common_rate {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) (B C : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ᶠ m : ℕ in atTop, B * x ^ m + C * y ^ m ≤ τ ^ m := by
  obtain ⟨τ, above, below⟩ := exists_between (max_lt hx.2 hy.2)
  obtain ⟨xτ, yτ⟩ := max_lt_iff.1 above
  have pos := hx.1.trans xτ
  have small := ((isLittleO_pow_pow_of_lt_left hx.1.le xτ).const_mul_left B).add
    ((isLittleO_pow_pow_of_lt_left hy.1.le yτ).const_mul_left C)
  exact ⟨τ, pos, below, small.eventuallyLE.mono fun m le =>
    (Real.le_norm_self _).trans (le.trans_eq (Real.norm_of_nonneg (by positivity)))⟩

/-- If `L η` is small enough, then there is a level `j` of truncation at which the total charge `A` is at most `w ^ m`,
and the two errors are exponentially small. -/
theorem exists_truncation_level {w : ℝ} (hw : 1 < w) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (Δ L : ℕ) (η θ : ℝ), 0 < L → 0 < η → L * η ≤ ε → 0 < θ → θ < 1 → ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
      ∀ᶠ m : ℕ in atTop, ∃ (x : ℝ) (j : ℕ), 1 ≤ x ∧
        let A := (x ^ j) ^ Δ * (1 + 2 * η + 2 / x) ^ m
        A ≤ w ^ m ∧ Δ * θ ^ j + A / 2 ^ (m / L) ≤ τ ^ m := by
  have above : 1 < min w 2 := lt_min hw one_lt_two
  refine ⟨Real.log (min w 2) / 12, div_pos (Real.log_pos above) (by norm_num), ?_⟩
  intro Δ L η θ L_pos η_pos negligible θ_pos θ_lt
  obtain ⟨u, hu⟩ : ∃ u, u = 1 + 4 * η := ⟨_, rfl⟩
  have u_gt : 1 < u := by linarith
  have u_pos : 0 < u := by linarith
  have u_small : u ^ (3 * L) ≤ min w 2 :=
    calc u ^ (3 * L) ≤ Real.exp (4 * η) ^ (3 * L) := by gcongr; linarith [Real.add_one_le_exp (4 * η)]
      _ ≤ Real.exp (Real.log (min w 2)) := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; linarith
      _ = min w 2 := Real.exp_log (by linarith)
  -- We truncate at `j = m / K`, where `K` is so large that the charge is at most `u ^ (2 m)`.
  obtain ⟨x, x_ge, x_large⟩ : ∃ x : ℝ, 1 ≤ x ∧ 2 / x ≤ 2 * η := ⟨max 1 η⁻¹, le_max_left _ _,
    (div_le_div_of_nonneg_left zero_le_two (inv_pos.2 η_pos) (le_max_right _ _)).trans_eq (div_inv_eq_mul _ _)⟩
  have x_pos : 0 < x := by linarith
  obtain ⟨K, K_large, K_pos⟩ :=
    (((tendsto_pow_atTop_atTop_of_one_lt u_gt).eventually_ge_atTop (x ^ Δ)).and (eventually_gt_atTop 0)).exists
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Set.Ioo (0 : ℝ) 1, y ^ K = θ := ⟨θ ^ (K⁻¹ : ℝ),
    ⟨by positivity, Real.rpow_lt_one θ_pos.le θ_lt (by positivity)⟩, Real.rpow_inv_natCast_pow θ_pos.le K_pos.ne'⟩
  obtain ⟨τ, τ_pos, τ_lt, rate⟩ := exists_common_rate hy ⟨inv_pos.2 u_pos, inv_lt_one_of_one_lt₀ u_gt⟩ (Δ / y ^ K) 2
  refine ⟨τ, τ_pos, τ_lt, rate.mono fun m rate => ⟨x, m / K, x_ge, ?_⟩⟩
  intro A
  have charge : A ≤ u ^ m * u ^ m := by
    refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) (by linarith) m) (by positivity) (by positivity)
    calc (x ^ (m / K)) ^ Δ = (x ^ Δ) ^ (m / K) := pow_right_comm _ _ _
      _ ≤ (u ^ K) ^ (m / K) := pow_le_pow_left₀ (by positivity) K_large _
      _ ≤ u ^ m := pow_mul u K _ ▸ pow_le_pow_right₀ u_gt.le (Nat.mul_div_le m K)
  refine ⟨charge.trans ?_, le_trans (add_le_add ?_ ?_) rate⟩
  · rw [← mul_pow, ← sq]
    exact pow_le_pow_left₀ (sq_nonneg u)
      ((pow_le_pow_right₀ u_gt.le (by omega)).trans (u_small.trans (min_le_left _ _))) m
  · rw [div_mul_eq_mul_div, le_div_iff₀ θ_pos, mul_assoc, ← pow_succ, ← pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hy.1.le hy.2.le (Nat.lt_mul_div_succ m K_pos).le) Δ.cast_nonneg
  · rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    calc A * u ^ m ≤ u ^ m * u ^ m * u ^ m := by gcongr
      _ = u ^ (3 * m) := by ring
      _ ≤ u ^ (3 * (L * (m / L + 1))) := pow_le_pow_right₀ u_gt.le (by have := Nat.lt_mul_div_succ m L_pos; omega)
      _ = (u ^ (3 * L)) ^ (m / L + 1) := by rw [← mul_assoc, pow_mul]
      _ ≤ 2 ^ (m / L + 1) := pow_le_pow_left₀ (by positivity) (u_small.trans (min_le_right _ _)) _
      _ = 2 * 2 ^ (m / L) := pow_succ' _ _

end OptimalRounds.Sparse
