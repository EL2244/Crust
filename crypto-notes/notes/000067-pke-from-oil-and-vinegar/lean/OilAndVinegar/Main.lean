import OilAndVinegar.Corollary
import OilAndVinegar.Corollary.Planted
import OilAndVinegar.Mosaic
import OilAndVinegar.Scheme
import OilAndVinegar.Scheme.FairCoins
import OilAndVinegar.SearchToDecision
import OilAndVinegar.Transposes

/-!
# Oil and vinegar implies public-key encryption

A public key lists inputs and outputs of a secret linear map. If its oil space is hard to find, then the outputs of a
closely related map look random (`SearchToDecision`). That map can be turned into an operator
`X ↦ A₁ X B₁ + ⋯ + A₆ X B₆`, which looks random on a few random inputs and keeps rank low (`Transposes`). Operators give
a noise of low rank that hides a mosaic (`Mosaic`). Alice and Bob then perform a Diffie–Hellman exchange on a noisy
mosaic, she inside the tiles and he across them (`Scheme`). For signature keys the hypothesis follows from the
one-wayness of the public map (`Corollary`).
-/

noncomputable section
namespace OilAndVinegar

/-! ## The theorem -/

/-- **The steps, put together.** -/
theorem scheme_from_search : SchemeFromSearch := by
  intro g g_pos g_le
  have γ_pos : 0 < g / 4 := by linarith
  have γ_le : g / 4 ≤ 1 := by linarith
  -- The mosaic lemma says how little the operators may shrink, and that determines `c`.
  obtain ⟨c₀, c₀_pos, mosaics_from_operators⟩ := mosaic_lemma (g / 4) γ_pos γ_le
  obtain ⟨c, c_pos, c_small, c_fits⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 700 ∧ c ≤ c₀ / 7 :=
    ⟨min (1 / 700) (c₀ / 7), lt_min (by norm_num) (by linarith), min_le_left .., min_le_right ..⟩
  refine ⟨c, c_pos, fun F _ _ _ _ _ type r K allowed range search => ?_⟩
  -- Step 1: the outputs of Φ look random.
  have decision := decision_from_search F type g c r K g_pos c_pos (by linarith) allowed range search
  -- Step 2: so do those of an operator.
  obtain ⟨ops, operators⟩ := operators_from_decision F type g c g_pos c_pos (by linarith) decision
  have suitable : ops.Suitable (g / 4) c₀ := operators.raise (by linarith)
  -- The mosaic lemma: the operators give a noise that hides a mosaic.
  obtain ⟨M, mosaics⟩ := mosaics_from_operators F ops suitable
  -- Step 3: the scheme.
  have works := scheme_from_mosaics F ops M (g / 4) c₀ γ_pos γ_le suitable mosaics
  exact ⟨ops, M, 7 * c, by linarith, by linarith, operators, mosaics.lower γ_pos γ_le (by linarith), works⟩

/-- **Theorem 1.1.** -/
theorem main_theorem : MainTheorem := by
  intro g g_pos g_le
  obtain ⟨c, c_pos, construction⟩ := scheme_from_search g g_pos g_le
  refine ⟨c, c_pos, fun F _ _ _ _ _ type r K allowed range search => ?_⟩
  exact (construction F type r K allowed range search).on_strings

/-! ## Signature keys -/

theorem hidden_oil_space_gives_hypothesis : HiddenOilSpaceGivesHypothesis := by
  intro F _ _ _ _ r p g c hr hp hg hc
  exact ⟨polarType_allowed, inRange_signature hr hg hc, fun hidden => hidden.searchSometimesFails hr hp hc⟩

theorem scheme_from_hidden_oil_space : SchemeFromHiddenOilSpace := by
  intro F _ _ _ _ _ r p γ hr hp γ_pos γ_lt hidden
  obtain ⟨c, c_pos, construction⟩ := scheme_from_search (4 * γ) (by linarith) (by linarith)
  obtain ⟨allowed, range, search⟩ := hidden_oil_space_gives_hypothesis F r p (4 * γ) c hr hp (by linarith) c_pos
  rw [show γ = 4 * γ / 4 by ring]
  exact construction F _ _ _ allowed range (search hidden)

/-- **The headline.** -/
theorem encryption_from_hidden_oil_space : EncryptionFromHiddenOilSpace := by
  intro F _ _ _ _ _ r p hr hp hidden
  have encryption := (scheme_from_hidden_oil_space F r p (1 / 5) hr hp (by norm_num) (by norm_num) hidden).on_strings
  exact ⟨encryption, fair_coins_suffice F encryption⟩

theorem one_wayness_hides_oil_space : OneWaynessHidesOilSpace := by
  intro F _ _ _ _ r hr one_way
  exact one_way.oilSpaceIsHidden hr

theorem one_wayness_gives_hypothesis : OneWaynessGivesHypothesis := by
  intro F _ _ _ _ r c hr hc one_way
  exact (one_way.oilSpaceIsHidden hr).searchSometimesFails hr (by norm_num) hc

/-- **Corollary 1.2.** -/
theorem encryption_from_one_wayness : EncryptionFromOneWayness := by
  intro F _ _ _ _ _ r hr one_way
  exact encryption_from_hidden_oil_space F r (7 / 8) hr (by norm_num) (one_way.oilSpaceIsHidden hr)

theorem encryption_from_unforgeability : EncryptionFromUnforgeability := by
  intro F _ _ _ _ _ r hash hr unforgeable
  exact encryption_from_hidden_oil_space F r (7 / 8) hr (by norm_num) (unforgeable.oilSpaceIsHidden hr)

/-! ## Planted totally isotropic spaces -/

theorem encryption_from_planted_space : EncryptionFromPlantedSpace := by
  intro F _ _ _ _ _ r b p hr hb hp hidden
  obtain ⟨c, c_pos, encryption_of⟩ := main_theorem (1 / 2) (by norm_num) (by norm_num)
  have encryption := encryption_of F .alternating _ _ nofun (Corollary.inRange_planted hr hb c_pos)
    (Corollary.searchSometimesFails_planted hr hb c_pos hp hidden)
  exact ⟨encryption, fair_coins_suffice F encryption⟩

end OilAndVinegar
