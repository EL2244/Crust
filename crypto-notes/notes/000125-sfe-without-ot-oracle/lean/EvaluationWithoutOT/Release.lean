import EvaluationWithoutOT.Release.Parameters

/-!
# Secure evaluation without key agreement (Theorems 7.1 and 1.1)

The oracle releases a tile gradually. The parties commit to their inputs and take turns sending tags, and whoever has
all the tags gets the tile. To guess all the tags of a party is hard, so the protocol is private. To guess a few is
easy, so an eavesdropper can finish every exchange that the parties have nearly finished.

* `Tiles` and `Oracle` define the oracle, and `Exchange` and `Protocol` the protocol.
* `Privacy`, `Security` and `Adjacent` show that the protocol is private.
* `Eavesdropper` and `Independence` show that Eve makes the views independent.
* `Parameters` chooses tags that are long enough for the one and short enough for the other.
-/

namespace EvaluationWithoutOT
open Release Filter

/-- **Theorem 7.1.** -/
theorem gradual_release : GradualRelease := by
  intro r pos few grows
  -- Our protocols are private on average over the oracle, and hence relative to one oracle.
  obtain ⟨ω, O, typical, real, ruleOut⟩ :=
    exists_oracle (polySize_services r) (protocol_runs r) (protocol_private few grows)
  -- Eve's growing record is also a final record, and an insider could make it too.
  have eve := eve_keeps_up r
  refine ⟨O, fun a b f noOR => ?_,
    ruleOut.noOT eve.final.insider, ruleOut.noKeyAgreement eve.final, ruleOut.noFairCoin eve⟩
  let T : FiniteTable := ⟨a, b, f, noOR⟩
  have hides := hides_of_games (f := f) (π := protocolFor r T) fun e => real.secure ⟨T, e⟩
  refine ⟨fun κ => (protocolFor r T κ).run (oracle (services r) ω), ?_, hides⟩
  exact
    { efficient := real.efficient T
      rounds := protocol_rounds pos T
      correct := protocol_correct typical T
      secure := hides.hides_negligibly (superpolynomial_pow grows) }

/-- **Theorem 1.1.** -/
theorem evaluation_without_key_agreement : EvaluationWithoutKeyAgreement := by
  intro R three grows
  let r (κ : ℕ) := min (max κ 1) ((R κ - 1) / 2)
  have fits (κ : ℕ) : 0 < r κ ∧ 2 * r κ + 1 ≤ R κ := by have := three κ; simp only [r]; omega
  have few : ∀ᶠ κ in atTop, r κ ≤ κ := (eventually_ge_atTop 1).mono fun κ _ => by simp only [r]; omega
  have grows : Tendsto r atTop atTop := tendsto_atTop.2 fun c => by
    filter_upwards [eventually_ge_atTop c, grows.eventually_ge_atTop (2 * c + 1)] with κ _ _
    simp only [r]; omega
  obtain ⟨O, protocols, noOT, noKeyAgreement, -⟩ := gradual_release r (fun κ => (fits κ).1) few grows
  refine ⟨O, fun a b f noOR => ?_, noOT, noKeyAgreement⟩
  obtain ⟨P, h, -⟩ := protocols a b f noOR
  exact ⟨P, { h with rounds := fun κ => (h.rounds κ).trans (fits κ).2 }⟩

end EvaluationWithoutOT
