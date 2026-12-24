import AlekhnovichSize.Size.FewVectors.Region
import AlekhnovichSize.Size.FewVectors.Rate

/-!
# Few vectors: the count is right (Appendix A.3)

This is the half of Theorem A.2(a) that has no circuits in it. It starts from two facts that security gives: the weights resist
Prange's algorithm (`Sound`), and the recipient corrects the noise without help from the syndromes (`Correctable`). The argument
retraces the count.

* A small KEM has the parameters of the count, up to constant factors (Lemma A.9, `Family.exists_scales`).
* With these parameters the noise is that of a binary symmetric channel (Lemma A.10, `Regime.likeChannel`), so the recipient is a
  decoder for that channel (`Family.regions`).
* Shannon's sphere-packing bound says how large the table must then be (`spherePacking_of_regions`).
* The syndromes are shortest at the rate one half (`rate_half_is_best`).
-/

noncomputable section
namespace AlekhnovichSize
open Filter Real Count FewVectors

/-- If the parameters have the orders of the count, then their constants are no better than the count's. -/
theorem FewVectors.Scales.sizeConstant_sq_le {l : Filter ℕ} [l.NeBot] {P : ℕ → Exchange} {c : ℕ} {φ α τA τB κA κB : ℝ}
    (s : Scales l P α τA τB κA κB) (h : Family l P c φ) : sizeConstant φ ^ 2 / 4 ≤ α * (κA * κB) := by
  obtain ⟨α0, τA0, τB0, κA0, κB0⟩ := s.positive
  let θ := τA * τB / (κA + κB)
  have θ0 : 0 < θ := by positivity
  have table : SpherePacking φ α (flipRate θ) :=
    spherePacking_of_regions (flipRate_pos θ0) (flipRate_lt_half θ).le α0 (by simpa [mul_comm] using s.table_grows h)
      (h.regions s (s.regime h))
  have syndromes : 1 ≤ 4 * θ ^ 2 * (κA * κB) := rate_half_is_best κA0 κB0
    (prange_limit h.large (by positivity) κA0 s.length s.kA s.tA (h.sound.mono fun _ h => h.recipient))
    (prange_limit h.large (by positivity) κB0 s.length s.kB s.tB (h.sound.mono fun _ h => h.sender))
  have nonneg : 0 ≤ sizeConstant φ := Real.sInf_nonneg (by rintro _ ⟨_, _, _, _, -, rfl⟩; positivity)
  calc sizeConstant φ ^ 2 / 4 ≤ (√α / θ) ^ 2 / 4 := by gcongr; exact sizeConstant_le α0 θ0 table
    _ ≤ (√α / θ) ^ 2 / 4 * (4 * θ ^ 2 * (κA * κB)) := le_mul_of_one_le_right (by positivity) syndromes
    _ = α * (κA * κB) := by rw [div_pow, sq_sqrt α0.le]; field_simp

/-- **Theorem A.2(a),** for the parameters of the exchange. -/
theorem few_vectors {ε : ℝ} (φ : ℝ) (c : ℕ) (hε : 0 < ε) : ∀ᶠ lam : ℕ in atTop, ∀ P : Exchange, P.Sound lam c →
    P.ℓA ≤ lam / logb 2 lam ^ 2 → P.Correctable (nearly lam) (2 ^ (-lam / 2 : ℝ)) (4 / 3 * min (1 / 2) (2 ^ (-φ * lam))) →
      (sizeConstant φ ^ 2 / 4 - ε) * (lam : ℝ) ^ 5 ≤ P.ℓA * P.kA * (P.ℓB * P.kB) := by
  -- Otherwise there are smaller exchanges for all `λ` in some ultrafilter.
  by_contra smaller
  rw [not_eventually, frequently_iff_neBot, ← exists_ultrafilter_iff] at smaller
  obtain ⟨l, le⟩ := smaller
  obtain ⟨large, smaller⟩ := le_inf_iff.1 le
  replace smaller : ∀ᶠ lam in l.toFilter, _ := le_principal_iff.1 smaller
  simp only [not_forall, not_le, exists_prop] at smaller
  obtain ⟨P, hP⟩ := smaller.choice
  simp only [eventually_and] at hP
  obtain ⟨sound, few, correctable, small⟩ := hP
  have family : Family l P c φ := ⟨large, sound, few, correctable⟩
  obtain ⟨α, τA, τB, κA, κB, scales⟩ :=
    family.exists_scales (B := sizeConstant φ ^ 2 / 4 - ε) (small.mono fun _ h => by linarith)
  have limit : α * (κA * κB) ≤ sizeConstant φ ^ 2 / 4 - ε := le_of_tendsto scales.product <| by
    filter_upwards [small, large (eventually_gt_atTop 0)] with lam small (pos : 0 < lam)
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  linarith [scales.sizeConstant_sq_le family]

end AlekhnovichSize
