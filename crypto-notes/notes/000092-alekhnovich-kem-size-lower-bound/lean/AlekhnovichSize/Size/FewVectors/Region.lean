import AlekhnovichSize.Size.FewVectors.Limits
import AlekhnovichSize.Size.FewVectors.SpherePacking

/-!
# The recipient is a decoder for the binary symmetric channel

This is the beginning of Step 1 in the proof of Theorem A.2(a). Fix vectors for the recipient on which it seldom fails, and for
which the noise is like that of the channel. The noise patterns that it then corrects are few, and the noise of the channel falls
among them about as often as the real noise does.
-/

noncomputable section
namespace AlekhnovichSize.FewVectors
open Complexity Cryptography Filter Finset Real Count

/-- The three inequalities on the set `𝒮`, at one length. -/
theorem exists_region {P : Exchange} {s ρ δ p ε : ℝ} (correct : P.Correctable s ρ δ) (δ0 : 0 < δ) (δ1 : δ ≤ 2 / 3) (p0 : 0 ≤ p)
    (p1 : p ≤ 1 / 2) (channel : (P.recipientErrors.pr fun e => ¬LikeChannel P p ε e) < 1 / 5)
    (likely : ρ ≤ (exp (-ε) * p) ^ P.ℓA) :
    ∃ S : Finset (Fin P.ℓB × Fin P.ℓA → F2), (#S : ℝ) ≤ 2 ^ (P.ℓA * P.ℓB - s) ∧
      1 / 6 ≤ exp (P.ℓB * (P.ℓA * ε)) * (bernoulliBits _ p).pr (· ∈ S) ∧
      (bernoulliBits _ p).pr (· ∉ S) ≤ exp (P.ℓB * (P.ℓA * ε)) * (5 / 4 * δ) := by
  obtain ⟨S, small, fails⟩ := correct
  have markov := (Law.pr_gt_le _ (fun _ => Law.pr_nonneg ..) (show 0 < 5 / 4 * δ by positivity)).trans
    (div_le_div_of_nonneg_right fails (by positivity))
  rw [show δ / (5 / 4 * δ) = 4 / 5 by field_simp] at markov
  rw [Law.pr_not] at channel
  obtain ⟨e, -, like, fails⟩ := Law.exists_of_pr_lt _ (E := LikeChannel P p ε) (markov.trans_lt (by linarith))
  have common (ξ) : ρ ≤ (P.column e).mass ξ := likely.trans ((like ξ).pow_le p0 p1)
  simp only [common, implies_true, and_true, not_lt] at fails
  have channel : bernoulliBits (Fin P.ℓB × Fin P.ℓA) p = ((bernoulliBits (Fin P.ℓA) p).iid (Fin P.ℓB)).map Function.uncurry :=
    Law.pi_uncurry _
  refine ⟨(S e).image Function.uncurry, (Nat.cast_le.2 card_image_le).trans (small e), ?_⟩
  simp only [channel, Law.pr_map, (Function.uncurry_injective (γ := F2)).mem_finset_image]
  constructor
  · rw [Law.pr_not] at fails
    exact le_trans (by linarith) ((Near.pr_iid like P.ℓB (· ∈ S e)).le (Law.pr_nonneg ..))
  · exact ((Near.pr_iid like P.ℓB (· ∉ S e)).symm.le (Law.pr_nonneg ..)).trans (mul_le_mul_of_nonneg_left fails (exp_pos _).le)

variable {l : Filter ℕ} {P : ℕ → Exchange} {c : ℕ} {φ θ α τA τB κA κB : ℝ}

/-- The table carries the key over the channel at the rate `1 / α`, with the exponent of failure `φ / α`. -/
theorem Family.regions (h : Family l P c φ) (s : Scales l P α τA τB κA κB) (regime : Regime (l.map P) θ) (ε : ℝ) (ε0 : 0 < ε) :
    ∀ᶠ lam in l, ∃ S : Finset (Fin (P lam).ℓB × Fin (P lam).ℓA → F2), DecodingRegion (flipRate θ) (1 / α) (φ / α) ε S := by
  have α0 := s.positive.1
  have p0 := flipRate_pos regime.pos
  have slack := mul_pos α0 ε0
  -- Every column is far more likely than `2^(-λ/2)`.
  have likely {q : ℝ} (q0 : 0 < q) : ∀ᶠ lam : ℕ in l, 2 ^ (-lam / 2 : ℝ) ≤ q ^ (P lam).ℓA := by
    obtain ⟨K, K0, hK⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (-logb 2 q))).exists
    filter_upwards [h.few, h.large (show ∀ᶠ lam : ℕ in atTop, lam / logb 2 lam ^ 2 * K ≤ lam / 2 by growth)]
      with lam few (small : _ ≤ _)
    rw [← le_logb_iff_rpow_le one_lt_two (by positivity), logb_pow]
    linarith [mul_le_mul_of_nonneg_right few K0.le, mul_le_mul_of_nonneg_left hK (P lam).ℓA.cast_nonneg]
  filter_upwards [h.correctable,
    eventually_map.1 (regime.likeChannel (ε := ε / 3 * log 2) (δ := 1 / 5) (by positivity) (by norm_num)),
    likely (mul_pos (exp_pos (-(ε / 3 * log 2))) p0), h.large (eventually_le_nearly (half_pos slack)),
    s.table_mul_le h (a := 1 / α - ε) (b := 1 - α * ε / 2) (by rw [mul_sub, mul_div_cancel₀ _ α0.ne']; linarith),
    s.table_mul_le h (a := φ / α - ε / 3) (b := φ) (by rw [mul_sub, mul_div_cancel₀ _ α0.ne']; linarith),
    (s.table_grows h).eventually (show ∀ᶠ N : ℕ in atTop, 9 ≤ N * ε by growth)]
    with lam correct channel likely (nearly : _ ≤ _) rate exponent big
  generalize P lam = P at *
  obtain ⟨S, small, inside, outside⟩ := exists_region correct (by positivity)
    (by linarith [min_le_left (1 / 2 : ℝ) (2 ^ (-φ * lam))]) p0.le (flipRate_lt_half θ).le channel likely
  have size : (Fintype.card (Fin P.ℓB × Fin P.ℓA) : ℝ) = P.ℓA * P.ℓB := by simp [mul_comm]
  rw [show exp (P.ℓB * (P.ℓA * (ε / 3 * log 2))) = 2 ^ (P.ℓA * P.ℓB * ε / 3) by rw [rpow_def_of_pos two_pos]; congr 1; ring]
    at inside outside
  rw [Nat.cast_mul] at big
  have grow {a b : ℝ} (le : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := rpow_le_rpow_of_exponent_le one_le_two le
  refine ⟨S, ?_, ?_, ?_⟩ <;> rw [size]
  · exact small.trans (grow (by linarith))
  · refine le_of_mul_le_mul_left (le_trans ?_ inside) (by positivity)
    rw [← rpow_add two_pos]
    exact (grow (b := -3) (by linarith)).trans (by norm_num)
  · have : 5 / 4 * (4 / 3 * min (1 / 2) (2 ^ (-φ * lam))) ≤ (2 : ℝ) ^ (-φ * lam + 1) := by
      rw [rpow_add two_pos, rpow_one]
      linarith [min_le_right (1 / 2 : ℝ) (2 ^ (-φ * lam)), rpow_pos_of_pos two_pos (-φ * lam)]
    refine outside.trans ((mul_le_mul_of_nonneg_left this (by positivity)).trans ?_)
    rw [← rpow_add two_pos]
    exact grow (by linarith)

end AlekhnovichSize.FewVectors
