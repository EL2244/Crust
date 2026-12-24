import OTThreshold.Criterion.Amplifiers
import OTThreshold.Criterion.RandomSigns
import OTThreshold.Threshold

/-! # The threshold for protocols (Theorem 11.1 and Remark 11.2)

The OT protocol is the amplifier of Theorem 10.1, with independent executions of the given protocol as its samples. No
protocol is past the threshold for unlimited parties, so Theorem 10.1 does not apply to the given one. It applies to an
imaginary source that the attacker cannot tell from the protocol, and which is found by boosting.

* `Descent` improves an estimate until no test finds its error, and `Boosting` does that in polynomial time.
* `Hybrid` turns an attacker into a test.
* `Transfer` puts the two together to find the imaginary source, and `Amplifiers` applies that to each party.
* `RandomSigns` lets the outputs be random signs with given means, as they are in the applications. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography Filter Topology Criterion

variable {A B : Type} [Coded A] [Coded B] {μ : ℕ → Law (A × B)} {I : Set ℕ} {Z : Set (ℕ → Advice)} {α a b : ℝ}

theorem amplifiers_work_on_protocols : AmplifiersWorkOnProtocols := fun _ _ _ _ _ hγ works _ hπ _ _ correlation alice bob =>
  works.isOTOn_withAdvice hγ hπ.generated.samplable hπ.outA hπ.outB correlation alice bob

/-- Past the threshold, Theorem 10.1 gives an amplifier with room to spare. -/
theorem exists_amplifier_with_room (margin : √(a * b) < α) :
    ∃ γ > 0, ∃ Amp : Amplifier F2 F2, Amp.WorksAt (α - γ) (a + γ) (b + γ) := by
  have positive : √(max a 0 * max b 0) ≤ √(a * b) := by
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
      simp only [max_eq_left, max_eq_right, ha, hb, mul_zero, zero_mul, Real.sqrt_zero, Real.sqrt_nonneg, le_rfl]
  have still : ∀ᶠ γ in 𝓝 (0 : ℝ), √((max a 0 + γ) * (max b 0 + γ)) < α - γ :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) <| by
      simpa only [add_zero, sub_zero] using positive.trans_lt margin
  obtain ⟨γ, hγ, past⟩ := still.exists_gt
  obtain ⟨Amp, works, -⟩ := threshold_for_sources _ _ _ (by positivity) (by positivity) past
  refine ⟨γ, hγ, Amp, fun κ S correlates => (works κ S correlates).imp_right (And.imp ?_ ?_)⟩ <;>
    exact fun secure knows => secure (knows.trans (by gcongr; exact le_max_left ..))

theorem HasParametersOn.exists_amplifier {π : ℕ → Protocol F2 F2} (h : HasParametersOn I π α a b) (hπ : IsPPT π)
    (margin : √(a * b) < α) : ∃ Amp : Amplifier F2 F2, Amp.WorksAt α a b ∧ IsOTOn I fun κ => Amp.run κ (π κ).source := by
  obtain ⟨correlation, alice, bob⟩ := h
  obtain ⟨γ, hγ, Amp, works⟩ := exists_amplifier_with_room margin
  refine ⟨Amp, fun κ S correlates => (works κ S (by linarith)).imp_right (And.imp ?_ ?_),
    works.isOTOn hγ hπ.generated.samplable hπ.outA hπ.outB correlation alice bob⟩ <;>
    exact fun secure knows => secure (by linarith)

/-- **Theorem 11.1,** for parties with the views `μ` and the outputs `X` and `Y`, against the advice in `Z`. -/
theorem Generated.threshold (hμ : Generated μ) {X : ℕ → A → F2} {Y : ℕ → B → F2} (hX : Efficient X) (hY : Efficient Y)
    (margin : √(a * b) < α) (correlation : ∀ᶠ κ in along I, α ≤ Source.correlation ⟨μ κ, X κ, Y κ⟩)
    (alice : ∀ z ∈ Z, Adv₂LE I (fun κ => advised (z κ) ((μ κ).map fun v => (v.1, Y κ v.2))) a)
    (bob : ∀ z ∈ Z, Adv₂LE I (fun κ => advised (z κ) ((μ κ).map fun v => (v.2, X κ v.1))) b) : OTExistsAgainst Z I :=
  let ⟨_, hγ, Amp, works⟩ := exists_amplifier_with_room margin
  hμ.otExistsAgainst_of_amplifier hX hY Amp fun z hz =>
    works.isOTOn_withAdvice hγ hμ.samplable hX hY correlation (alice z hz) (bob z hz)

theorem threshold_for_protocols : ThresholdForProtocols := fun _ hπ _ ⟨_, _, _, margin, correlation, alice, bob⟩ =>
  OTExistsAgainst.otExistsOn <| hπ.generated.threshold hπ.outA hπ.outB margin correlation
    (forall_eq.2 fun f => alice f.unadvised) (forall_eq.2 fun f => bob f.unadvised)

theorem threshold_against_advice : ThresholdAgainstAdvice := fun _ hπ _ _ _ _ _ => hπ.generated.threshold hπ.outA hπ.outB

/-! ## The form in which it is applied -/

/-- Theorem 11.1, for parties who output random signs with the means `f` and `g`. -/
theorem Generated.threshold_signs (hμ : Generated μ) (f : Predictor A) (g : Predictor B) (margin : √(a * b) < α)
    (correlation : ∀ᶠ κ in along I, α ≤ (μ κ).ex fun v => f.mean κ v.1 * g.mean κ v.2)
    (alice : ∀ z ∈ Z, ∀ h : Predictor (A × Advice),
      LimsupLE I (fun κ => (μ κ).ex fun v => (h.run κ (v.1, z κ)).ex fun t => 2 * g.mean κ v.2 * t.val - t.val ^ 2) a)
    (bob : ∀ z ∈ Z, ∀ h : Predictor (B × Advice),
      LimsupLE I (fun κ => (μ κ).ex fun v => (h.run κ (v.2, z κ)).ex fun t => 2 * f.mean κ v.1 * t.val - t.val ^ 2) b) :
    OTExistsAgainst Z I := by
  -- The parties toss enough coins to draw their signs.
  obtain ⟨m, X, hm, hX, meanX⟩ := exists_sign (μ := μ) f Prod.fst (by efficient [hμ.samplable.call])
  obtain ⟨n, Y, hn, hY, meanY⟩ := exists_sign (μ := μ) g Prod.snd (by efficient [hμ.samplable.call])
  have coins : PolyTime fun κ => m κ + n κ := by efficient [hm.call, hn.call]
  have meanX := meanX (fun κ => m κ + n κ) fun _ => Nat.le_add_right ..
  have meanY := meanY (fun κ => m κ + n κ) fun _ => Nat.le_add_left ..
  -- The signs are past the threshold, with a slightly smaller correlation.
  obtain ⟨α', margin, smaller⟩ := exists_between margin
  refine (hμ.withTapes coins).threshold hX hY margin ?_ (fun z hz => ?_) fun z hz => ?_
  · filter_upwards [correlation, (NegligibleOn.div_two_pow 4).eventually_le (sub_pos.2 smaller)] with κ correlation tiny
    exact le_trans (by linarith) (meanX.le_correlation meanY (fun _ _ => f.abs_mean_le ..) κ)
  · exact meanY.adv₂LE coins Prod.fst z (alice z hz)
  · exact fun f => (meanX.adv₂LE coins Prod.snd z (bob z hz) f).mono
      (fun κ => (μ κ).ex_mono fun _ => ((randomTape _).ex_comm (randomTape _) _).le) le_rfl

/-- Against uniform predictors, random signs with the means `f` and `g` are past the threshold. -/
structure PastThreshold (I : Set ℕ) (μ : ℕ → Law (A × B)) (f : Predictor A) (g : Predictor B) (α a b : ℝ) : Prop where
  margin : √(a * b) < α
  correlation : ∀ᶠ κ in along I, α ≤ (μ κ).ex fun v => f.mean κ v.1 * g.mean κ v.2
  alice : ∀ h : Predictor A,
    LimsupLE I (fun κ => (μ κ).ex fun v => (h.run κ v.1).ex fun t => 2 * g.mean κ v.2 * t.val - t.val ^ 2) a
  bob : ∀ h : Predictor B,
    LimsupLE I (fun κ => (μ κ).ex fun v => (h.run κ v.2).ex fun t => 2 * f.mean κ v.1 * t.val - t.val ^ 2) b

theorem PastThreshold.otExistsOn {f : Predictor A} {g : Predictor B} (past : PastThreshold I μ f g α a b)
    (hμ : Generated μ) : OTExistsOn I :=
  OTExistsAgainst.otExistsOn <| hμ.threshold_signs f g past.margin past.correlation
    (forall_eq.2 fun h => past.alice h.unadvised) (forall_eq.2 fun h => past.bob h.unadvised)

end OTThreshold
