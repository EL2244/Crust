import SearchToDecision.Uniformity.Concentration
import SearchToDecision.Analysis.Gowers
import SearchToDecision.Uniformity.Typical
import SearchToDecision.Uniformity.Matching

/-!
# Every invariant is Gowers-uniform at most codes (second half of Lemma 11.2)

If uniformity failed on a constant fraction of the codes, the function `Φ` of `Uniformity/Correlogram` would have a noticeable
variance there. Since every invariant is concentrated, a quarter of the codes would then have a few heavy frequencies that tell
nearly all pairs of columns apart (`Uniformity/Typical`). A circuit can find these frequencies and match the columns
(`Uniformity/Matching`).
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter
open Fintype (card)
open Cancellation (Step)

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- Unless there is a weak solver, few codes have a constant number of heavy frequencies that separate nearly all triples. -/
theorem few_separating : ∃ δ > 0, ∀ r a : ℕ, ∀ᶠ X in hard F A, ∀ Φ : X.Mat → Step F X.Row X.Col → ℝ, X.Correlogram Φ X.s →
    ℙ[Y, ∃ b : Fin r → Step F X.Row X.Col, SeparatingFrequencies (Φ Y) (1 / X.N ^ a) δ Y b] < 1 / 4 := by
  classical
  obtain ⟨δ, pos, none⟩ := no_shortlists F A
  refine ⟨δ / card Fˣ, by positivity, fun r a => ?_⟩
  let C : ℝ := 300 * (2 * card F) ^ 2 * 8 ^ 2 * 4
  filter_upwards [none (2 * a + 3 + (a + 1) * r * 2), of_large (large_le_length F A (2 * r * (C + 1) + 1)),
    of_large (large_le_length F A (16 * card F ^ 2)), of_large (large_one_le_s F A), of_large (large_dimension F A 0),
    of_large (large_fits F A (r + card F + card Fˣ))] with X none hC hq hs dimension fits Φ hΦ
  have sum : card (X.Row ⊕ X.Col) = X.k + X.N := Fintype.card_sum
  have := fits (X.Row ⊕ X.Col) (by omega)
  have := fits (Fin r) (by rw [Fintype.card_fin]; omega)
  have := fits F (by omega)
  have := fits Fˣ (by omega)
  have one_le := X.one_le_length
  refine lt_of_not_ge fun many => none ?_
  have lists := hΦ.shortlists hs (by positivity) (by bound) many
  rw [mul_div_cancel₀ _ (by positivity)] at lists
  refine lists.mono ?_ ?_
  · have large : (1 : ℝ) ≤ X.N ^ (2 * a + 2) * X.s := by bound
    have coordinates : (card ((X.Row ⊕ X.Col) × F) : ℝ) ≤ 2 * X.N * card F := by
      rw [Fintype.card_prod]
      exact_mod_cast Nat.mul_le_mul_right (card F) (show card (X.Row ⊕ X.Col) ≤ 2 * X.N by omega)
    calc 2 * r * (300 * card ((X.Row ⊕ X.Col) × F) ^ 2 / (1 / X.N ^ a / 8) ^ 2 * (4 * X.s) + 1) + 1
        ≤ 2 * r * (300 * (2 * X.N * card F) ^ 2 / (1 / X.N ^ a / 8) ^ 2 * (4 * X.s) + X.N ^ (2 * a + 2) * X.s) +
            X.N ^ (2 * a + 2) * X.s := by gcongr
      _ = (2 * r * (C + 1) + 1) * X.N ^ (2 * a + 2) * X.s := by
          simp only [C, div_div, one_div_pow, div_div_eq_mul_div]
          ring
      _ ≤ X.N ^ (2 * a + 3) * X.s := by grw [hC, ← pow_succ']
      _ ≤ _ := by gcongr _ ^ ?_ * _; omega
  · calc 1 / (X.N : ℝ) ^ (2 * a + 3 + (a + 1) * r * 2)
        ≤ 1 / X.N ^ ((a + 1) * r * 2) := by gcongr; omega
      _ = ((1 / X.N ^ a / X.N) ^ r) ^ 2 := by ring
      _ ≤ ((1 / X.N ^ a / (16 * card F ^ 2)) ^ r) ^ 2 := by gcongr

/-- Unless there is a weak solver, the variance of `Φ Y` is negligible at most codes. -/
theorem correlogram_is_flat (hq : 4 ≤ card F) (a : ℕ) {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ X in hard F A,
    ∀ Φ : X.Mat → Step F X.Row X.Col → ℝ, X.Correlogram Φ X.s → ℙ[Y, 1 / X.N ^ a ≤ Var (Φ Y)] ≤ γ := by
  classical
  obtain ⟨δ, δ_pos, few⟩ := few_separating F A
  obtain ⟨g, g_pos, low⟩ := large_lowWeight F A
  have g_ge : (0 : ℝ) < 1 / g := by positivity
  have g_le : 1 / (g : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 g_pos) g.cast_nonneg
  obtain ⟨ε, ε_pos, ε_le, ε_small⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / g / 20 ∧ ε ≤ δ / 2 :=
    ⟨min (1 / g / 20) (δ / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (half_pos δ_pos) (show 1 - 1 / (g : ℝ) / 2 / 2 < 1 by linarith only [g_ge])
  filter_upwards [few r ((a + 1) * 2), hard_resize (concentration F A 2 (a + 1) (γ := min γ (ε / 8)) (by positivity)) 1,
    of_large (low (a + 1 + 1)), of_large (large_le_length F A (8 * card F)), of_large (large_le_length F A (8 / ε)),
    of_large (large_one_le_s F A)] with X few concentrated low hN long hs Φ hΦ
  have two := two_le_card_field (F := F)
  have eight : (8 : ℝ) ≤ X.N := by linarith only [hN, two]
  have N_pos : (0 : ℝ) < X.N := by linarith only [eight]
  rw [div_le_iff₀ ε_pos] at long
  obtain ⟨i₀, j₀, distinct⟩ :=
    Fintype.exists_pair_of_one_lt_card (α := X.Col) (Nat.one_lt_cast.1 (show (1 : ℝ) < X.N by linarith))
  -- The precision is `κ = N^(-a-1)`.
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, 1 / X.N ^ (a + 1) = κ := ⟨_, rfl⟩
  have κ_pos : 0 < κ := hκ ▸ by positivity
  have κ_le : κ ≤ 1 := hκ ▸ div_le_self zero_le_one (one_le_pow₀ X.one_le_length)
  have precision : 1 / X.N ^ a = κ * X.N := by rw [← hκ, pow_succ]; field_simp
  rw [pow_succ _ (a + 1), ← div_div, hκ] at low
  rw [pow_mul, ← one_div_pow, hκ] at few
  have near (i j : X.Col) : ∃ z, ℙ[Y, κ < |agreeWeight Φ ((i, j), 1) Y / 2 - z|] ≤ min γ (ε / 8) :=
    hκ ▸ concentrated (X.s + X.s + 1 + 1) (by linarith only [hs]) (by nlinarith only [eight, hs]) _ _ (hΦ.invariant i j 1)
      Finset.card_le_two
  obtain ⟨z, hz⟩ := near i₀ i₀
  obtain ⟨z', hz'⟩ := near i₀ j₀
  simp only [agreeWeight_self] at hz
  -- If the variance is large on a fraction `γ` of the codes, then by concentration it is large on most.
  refine le_of_not_gt fun often => (few Φ hΦ).not_ge ?_
  obtain ⟨Y₀, -, large, typical⟩ := Law.exists_of_pr_lt _ ((hz.trans (min_le_left _ _)).trans_lt often)
  have variance : ℙ[Y, ε * Var (Φ Y) < 2 * κ] ≤ 1 / 8 := by
    refine le_trans (Law.pr_mono _ fun Y small => lt_of_not_ge fun close => small.not_ge ?_)
      ((hz.trans (min_le_right _ _)).trans (by linarith only [ε_le, g_le]))
    have bound : κ * (X.N - 4) ≤ Var (Φ Y) := by
      linarith only [large, precision, (abs_le.1 close).1, (abs_le.1 (not_lt.1 typical)).2]
    calc 2 * κ ≤ ε * (X.N - 4) * κ := by gcongr; linarith only [long, ε_le, g_le]
      _ ≤ ε * Var (Φ Y) := by grw [← bound, mul_comm κ, mul_assoc]
  have light : lowWeightCount F X.Col g * (card F / (card F : ℝ) ^ X.k) ≤ κ / 8 :=
    calc lowWeightCount F X.Col g * (card F / (card F : ℝ) ^ X.k)
        ≤ lowWeightCount F X.Col g ^ 2 * (card F / (card F : ℝ) ^ X.k) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow two_ne_zero _) (by positivity)
      _ = lowWeightCount F X.Col g ^ 2 / (card F : ℝ) ^ X.k * card F := by ring
      _ ≤ κ / (8 * card F) * card F := by grw [low.1, ← hN]
      _ = κ / 8 := by field_simp
  -- So a quarter of the codes would have separating frequencies.
  refine (hΦ.many_separating (by omega) g_pos κ_pos ε_pos (by linarith only [ε_le])
    ((div_le_iff₀ N_pos).2 (by linarith only [long])) distinct variance light
    (low.2.trans (div_le_div₀ zero_le_one κ_le (by norm_num) eight)) (hz'.trans (min_le_right _ _)) r).trans (Law.pr_mono _ ?_)
  rintro Y ⟨b, heavy, rare⟩
  exact ⟨b, heavy, rare.trans (by linarith only [hr, ε_small])⟩

/-- **Lemma 11.2 (Gowers uniformity).** Unless there is a weak solver, a polynomial number of invariants are all uniform, of
any widths, on the whole equivalence class of most codes. -/
theorem gowers_uniformity (hq : 4 ≤ card F) (h a : ℕ) {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ X in hard F A,
    ∀ (J : Type) [Fintype J] (f : J → X.Mat → ℝ) (m : J → ℕ), card J ≤ X.N ^ a →
      (∀ j, ∃ B, X.Invariant (f j) B X.s ∧ B.card ≤ h) →
        ℙ[Y : X.Mat, ∃ (j : J) (g : MonomialMap F X.Col), ¬UniformAt (1 / X.N ^ a) (m j) (f j) (Y * g.matrix)] ≤ γ := by
  filter_upwards [hard_resize (correlogram_is_flat F A hq (10 * a + 4 * h) hγ) 1, of_large (large_le_length F A 7),
    of_large (large_le_length F A (card F)), of_large (large_one_le_s F A)] with X flat seven hN hs J _ f m few invariants
  rcases isEmpty_or_nonempty J with empty | nonempty
  · exact (Law.pr_eq_zero _ fun _ ⟨j, _⟩ => empty.elim j).trans_le hγ.le
  choose B invariant marked using invariants
  refine le_trans (Law.pr_mono _ ?_) (flat (2 * X.s + 5) (by linarith only [hs]) (by nlinarith only [seven, hs]) _
    (correlogram_familyCorrelation m (fun j => (invariant j).estimates) fun j => (invariant j).rows))
  rintro Y ⟨j, g, fails⟩
  have members_le : (card J : ℝ) ≤ X.N ^ a := by exact_mod_cast few
  have guesses : (card F * X.N : ℝ) ^ (B j).card ≤ (X.N * X.N) ^ h :=
    le_trans (by gcongr) (pow_le_pow_right₀ (by nlinarith only [seven]) (marked j))
  calc 1 / (X.N : ℝ) ^ (10 * a + 4 * h)
      = (1 / X.N ^ a * ((1 / X.N ^ a) ^ 4 / (X.N * X.N) ^ h)) ^ 2 := by ring
    _ ≤ (1 / card J * ((1 / X.N ^ a) ^ 4 / (card F * X.N : ℝ) ^ (B j).card)) ^ 2 := by gcongr (1 / ?_ * (_ / ?_)) ^ 2
    _ ≤ Var (familyCorrelation m f Y) := le_variance_familyCorrelation (invariant j).abs_le (invariant j).marked fails

end SearchToDecision
