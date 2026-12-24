import AlekhnovichSize.Size.Weights
import AlekhnovichSize.Size.FewVectors.Collision
import Shared.LinearAlgebra.Compactness
import Shared.LinearAlgebra.Means

/-!
# A small KEM has the parameters of the count (Lemma A.9)

If `|pk| ⋅ |ct| = O(λ⁵)`, then the weights and the table are `Θ(λ)`, and the syndromes have `Θ(λ²)` bits. After taking
logarithms, this is a system of linear inequalities.

Where the paper passes to a subsequence, we take limits along an ultrafilter, on which every bounded sequence converges.
-/

noncomputable section
namespace AlekhnovichSize.FewVectors
open Filter Real Topology

/-- A party whose syndromes are short pays for it with more errors, and one whose syndromes are long saves few. -/
private theorem log_weight_ge {L t r m a : ℝ} (L0 : 0 < L) (t0 : 0 < t) (r0 : 0 < r) (m0 : 0 < m)
    (h : L / 6 ≤ t * logb 2 (1 + 2 * m / r)) (lo : 1 / 4 ≤ a) (hi : a ≤ 1) : log L ≤ log t + a * (log m - log r) + 48 := by
  have y0 : 0 < 2 * m / r := by positivity
  have concave := log_le_sub_one_of_pos (x := (1 + 2 * m / r) ^ a) (by positivity)
  have subadditive := rpow_add_le_add_rpow zero_le_one y0.le (by linarith) hi
  rw [log_rpow (by positivity)] at concave
  rw [one_rpow] at subadditive
  have one : 1 ≤ 1 + 2 * m / r := by linarith
  have power : logb 2 (1 + 2 * m / r) ≤ 8 * (2 * m / r) ^ a := by
    linarith [logb_two_le_two_mul_log one, mul_le_mul_of_nonneg_right lo (log_nonneg one)]
  have logs := log_le_log L0 (show L ≤ 48 * t * (2 * m / r) ^ a by linarith [mul_le_mul_of_nonneg_left power t0.le])
  simp (disch := positivity) only [log_mul, log_div, log_rpow] at logs
  linarith [log_le_sub_one_of_pos (x := 48) (by norm_num), mul_le_one₀ hi log_two_pos.le log_two_lt_one.le]

/-- **Lemma A.9,** for real parameters. `L` is the security level and `N` the number of shared bits. -/
theorem orders_bounded {L N tA tB kA kB B : ℝ} (L0 : 0 < L) (N0 : 0 < N) (tA0 : 0 < tA) (tB0 : 0 < tB) (kA0 : 0 < kA)
    (kB0 : 0 < kB) (table : L ≤ 128 * N * exp (-(tA * tB / (kA + kB) / 16))) (recipient : L / 6 ≤ tA * logb 2 (1 + 2 * kB / kA))
    (sender : L / 6 ≤ tB * logb 2 (1 + 2 * kA / kB)) (small : N * (kA * kB) ≤ B * L ^ 5) :
    ∀ j, |log (![N / L, tA / L, tB / L, kA / L ^ 2, kB / L ^ 2] j)| ≤ 10 * log B + 10000 := by
  have B0 : 0 < B := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) small) (by positivity)
  have θ0 : 0 < tA * tB / (kA + kB) := by positivity
  have table := log_le_log L0 table
  have small := log_le_log (by positivity) small
  have overlap := log_le_sub_one_of_pos (div_pos θ0 (show (0 : ℝ) < 48 by norm_num))
  have A₁ := log_weight_ge L0 tA0 kA0 kB0 recipient (by norm_num) le_rfl
  have A₂ := log_weight_ge L0 tA0 kA0 kB0 recipient le_rfl (by norm_num)
  have B₁ := log_weight_ge L0 tB0 kB0 kA0 sender (by norm_num) le_rfl
  have B₂ := log_weight_ge L0 tB0 kB0 kA0 sender le_rfl (by norm_num)
  have length : log (kA + kB) ≤ log (2 * kB) ∨ log (kA + kB) ≤ log (2 * kA) :=
    (le_total kA kB).imp (fun _ => log_le_log (by positivity) (by linarith)) fun _ => log_le_log (by positivity) (by linarith)
  have := log_le_log kA0 (le_add_of_nonneg_right kB0.le)
  have := log_le_log kB0 (le_add_of_nonneg_left kA0.le)
  have := log_le_sub_one_of_pos (x := 48) (by norm_num)
  have := log_le_sub_one_of_pos (x := 128) (by norm_num)
  have := log_two_lt_one
  simp (disch := positivity) only [log_mul, log_div, log_pow, log_exp, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, abs_le, Nat.cast_ofNat] at table small overlap length ⊢
  rcases length with length | length <;> and_intros <;> linarith

/-- Exchanges `P λ` that meet the hypotheses of Theorem A.2(a), as `λ → ∞` along the filter `l`. -/
structure Family (l : Filter ℕ) (P : ℕ → Exchange) (c : ℕ) (φ : ℝ) : Prop where
  large : l ≤ atTop
  sound : ∀ᶠ lam in l, (P lam).Sound lam c
  few : ∀ᶠ lam : ℕ in l, (P lam).ℓA ≤ lam / logb 2 lam ^ 2
  correctable : ∀ᶠ lam : ℕ in l, (P lam).Correctable (nearly lam) (2 ^ (-lam / 2 : ℝ)) (4 / 3 * min (1 / 2) (2 ^ (-φ * lam)))

/-- Asymptotically, the table has `α λ` bits, the weights are `τA λ` and `τB λ`, and the syndromes have `κA λ²` and `κB λ²`
bits. -/
structure Scales (l : Filter ℕ) (P : ℕ → Exchange) (α τA τB κA κB : ℝ) : Prop where
  positive : 0 < α ∧ 0 < τA ∧ 0 < τB ∧ 0 < κA ∧ 0 < κB
  table : Tendsto (fun lam : ℕ => ((P lam).ℓA * (P lam).ℓB / lam : ℝ)) l (𝓝 α)
  tA : Tendsto (fun lam : ℕ => ((P lam).tA / lam : ℝ)) l (𝓝 τA)
  tB : Tendsto (fun lam : ℕ => ((P lam).tB / lam : ℝ)) l (𝓝 τB)
  kA : Tendsto (fun lam : ℕ => ((P lam).kA / lam ^ 2 : ℝ)) l (𝓝 κA)
  kB : Tendsto (fun lam : ℕ => ((P lam).kB / lam ^ 2 : ℝ)) l (𝓝 κB)

variable {l : Filter ℕ} {P : ℕ → Exchange} {c : ℕ} {φ B : ℝ}

/-- The table has to grow exponentially with the overlap. -/
theorem Family.table_large (h : Family l P c φ) :
    ∀ᶠ lam : ℕ in l, lam ≤ 128 * ((P lam).ℓA * (P lam).ℓB) * exp (-((P lam).overlap / 16)) := by
  have sizes : ∀ᶠ lam : ℕ in atTop, (24 : ℝ) ≤ lam ∧ lam / logb 2 lam ^ 2 ≤ lam / 4 ∧
      (lam : ℝ) ^ c * 2 ^ (-(lam / 4) : ℝ) ≤ 1 / 12 := by growth
  filter_upwards [h.sound, h.few, h.correctable, h.large sizes, h.large (eventually_spread c 48),
    h.large (eventually_le_nearly one_half_pos)] with lam sound few correctable ⟨big, quarter, rare⟩ spread half
  generalize P lam = P at *
  have n0 : (0 : ℝ) < P.n := by exact_mod_cast sound.n_pos
  have front : (P.tB * P.kA / P.n : ℝ) ≤ P.tB := (div_le_iff₀ n0).2 (by gcongr; exact Nat.le_add_right ..)
  have := bits_le_of_correctable sound.toAdmissible correctable
    (by exact_mod_cast show (48 * P.ℓA : ℝ) ≤ P.tB by linarith [(spread P sound).2]) (by linarith)
    (by linarith [min_le_left (1 / 2 : ℝ) (2 ^ (-φ * lam))]) (by positivity) <| by
      rw [← rpow_natCast, ← rpow_add two_pos]
      exact le_trans (mul_le_mul (by exact_mod_cast (show P.ℓB ≤ P.kA + P.kB by have := sound.vectors; omega).trans sound.length)
        (rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (by positivity) (by positivity)) rare
  linarith

/-- **Lemma A.9.** If `|pk| ⋅ |ct| = O(λ⁵)`, then all parameters have the orders of the count. -/
theorem Family.exists_scales {l : Ultrafilter ℕ} (h : Family l P c φ)
    (small : ∀ᶠ lam : ℕ in l, (P lam).ℓA * (P lam).ℓB * ((P lam).kA * (P lam).kB) ≤ B * (lam : ℝ) ^ 5) :
    ∃ α τA τB κA κB, Scales l P α τA τB κA κB := by
  let ratio (lam : ℕ) : Fin 5 → ℝ :=
    ![(P lam).ℓA * (P lam).ℓB / lam, (P lam).tA / lam, (P lam).tB / lam, (P lam).kA / lam ^ 2, (P lam).kB / lam ^ 2]
  have bounded : ∀ᶠ lam in l, (∀ j, 0 < ratio lam j) ∧ ∀ j, |log (ratio lam j)| ≤ 10 * log B + 10000 := by
    filter_upwards [h.sound, h.table_large, small, h.large (eventually_le_nearly one_half_pos), h.large (eventually_gt_atTop 0)]
      with lam sound table small half (pos : 0 < lam)
    obtain ⟨⟨ℓA0, ℓB0, tA0, tB0⟩, -, vectors⟩ := sound.toAdmissible
    have kA0 : 0 < (P lam).kA := by omega
    have kB0 : 0 < (P lam).kB := by omega
    have lam0 : (0 : ℝ) < lam := by positivity
    have recipient := sound.recipient.le_weight_mul_log rfl (by linarith) sound.le_kA
    have sender := sound.sender.le_weight_mul_log (add_comm ..) (by linarith) sound.le_kB
    refine ⟨?_, orders_bounded lam0 (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by simpa only [Exchange.overlap, Exchange.n, Nat.cast_add] using table) (by linarith) (by linarith) small⟩
    simp only [ratio, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]
    and_intros <;> positivity
  have converges (j) : ∃ a, 0 < a ∧ Tendsto (ratio · j) l (𝓝 a) := by
    obtain ⟨x, -, lim⟩ := isCompact_Icc.exists_tendsto_ultrafilter l (bounded.mono fun _ h => Set.mem_Icc.2 (abs_le.1 (h.2 j)))
    exact ⟨exp x, exp_pos x, ((continuous_exp.tendsto x).comp lim).congr' (bounded.mono fun _ h => exp_log (h.1 j))⟩
  choose a pos lim using converges
  exact ⟨a 0, a 1, a 2, a 3, a 4, ⟨pos 0, pos 1, pos 2, pos 3, pos 4⟩, lim 0, lim 1, lim 2, lim 3, lim 4⟩

end AlekhnovichSize.FewVectors
