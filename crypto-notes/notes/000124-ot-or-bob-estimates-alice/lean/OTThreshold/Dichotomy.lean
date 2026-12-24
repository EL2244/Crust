import OTThreshold.Dichotomy.Transcript

/-! # The dichotomy (Section 12)

Without io-OT, Bob knows Alice's estimate (`Headline`). Rounding makes it a forecast on which they agree exactly
(`Forecast`), and a list of forecasts makes the protocol trivial (`Trivial`). A trivial protocol is no better a weak OT than
plain communication is (`Transcript`). In particular it is not an OT, which closes the circle. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography Filter

theorem common_forecast : CommonForecast := fun noOT π hπ δ hδ I hI => by
  classical
  obtain ⟨J, sub, hJ, ⟨F⟩⟩ := (hπ.generated.belowThreshold noOT).exists_forecast hπ.outB hδ I hI
  let c := F.toCommonValue.map gridPoint
  have values (ρ : Law (Grid δ)) : (ρ.map gridPoint).support ⊆ Finset.univ.image (gridPoint : Grid δ → _) := fun _ h =>
    let ⟨z, _, eq⟩ := Law.mem_support_map.1 h
    Finset.mem_image.2 ⟨z, Finset.mem_univ z, eq⟩
  refine ⟨J, sub, hJ, ⟨c.alice, c.ppt_alice⟩, ⟨c.bob, c.ppt_bob⟩, _, fun _ _ => ⟨values _, values _⟩, c.agree, fun T => ?_⟩
  simp only [Law.ex_const_mul]
  exact F.calibrated.map (value' := id) (ptime_table gridPoint .self).polyTime (fun _ => rfl) T

/-- **Proposition 12.5.** -/
theorem all_protocols_trivial (noOT : ¬IoOTExists) : AllProtocolsTrivial := fun _ _ _ _ _ _ _ hπ _ hδ =>
  (hπ.generated.belowThreshold noOT).trivial hπ hδ

/-- If all protocols are trivial, then no weak OT protocol beats plain communication. -/
theorem AllProtocolsTrivial.one_le (all : AllProtocolsTrivial) {π : ℕ → Protocol Sent Received} {I : Set ℕ} {p q ε : ℝ}
    (hπ : IsPPT π) (hI : I.Infinite) (weak : IsWeakOTOn I π p q ε) : 1 ≤ p + q + 2 * ε :=
  le_of_forall_pos_le_add fun γ hγ => by
    obtain ⟨J, sub, hJ, trivial⟩ := all _ _ π hπ (γ / 12) (by positivity) I hI
    linarith [weak.le_of_trivial hπ trivial sub hJ]

theorem dichotomy : Dichotomy :=
  ⟨all_protocols_trivial, fun all ⟨_, hI, _, hπ, ot⟩ => by linarith [all.one_le hπ hI ot.isWeakOTOn]⟩

theorem weak_ot_needs_ot : WeakOTNeedsOT := fun _ _ _ _ _ hπ hI weak lt => by
  by_contra noOT
  exact not_le.2 lt ((all_protocols_trivial noOT).one_le hπ hI weak)

end OTThreshold
