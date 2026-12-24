import OTThreshold.Channels.Unfair
import OTThreshold.Headline.BestEstimate
import OTThreshold.WeakOT.FromOutputs

/-! # Small tests of the definitions, and numbers that the paper quotes -/

noncomputable section
namespace OTThreshold.Sanity
open Complexity Cryptography

/-- The hypothesis of the threshold is no stronger than its conclusion. -/
theorem otExistsOn_iff (I : Set ℕ) : OTExistsOn I ↔ ∃ π, IsPPT π ∧ IsPastThresholdOn I π :=
  ⟨fun ⟨_, hπ, ot⟩ => FromOutputs.exists_pastThreshold le_rfl le_rfl (by norm_num) (by simp) hπ ot.isWeakOTOn,
    fun ⟨π, hπ, past⟩ => threshold_for_protocols π hπ I past⟩

/-- The imitation of Rabin's channel in Table 2. Bob's first coin is his bit, and he sends it if his second coin is `1`. -/
def sometimesSent : Protocol F2 F2 where
  coins := 2
  rounds := 2
  sayA _ := []
  sayB v := if v.tape.getD 1 0 = 1 then [v.tape.getD 0 0 == 1] else []
  outA v := match v.messages with
    | [_, [bit]] => if bit then 1 else 0
    | _ => v.tape.getD 0 0
  outB v := v.tape.getD 0 0

/-- It is exactly at the threshold, since Bob knows whether Alice has his bit. -/
theorem sometimesSent_parameters : sometimesSent.source.correlation = 1 / 2 ∧
    adv₂ sometimesSent.source.forAlice = 1 / 2 ∧ adv₂ sometimesSent.source.forBob = 1 / 2 := by
  have tapes (φ : Tape → ℝ) : (randomTape 2).ex φ = (unif F2).ex fun a => (unif F2).ex fun b => φ [a, b] :=
    (ex_unif_equiv (finTwoArrowEquiv F2).symm _).symm.trans (ex_unif_pair _)
  have alice : IsCondMean sometimesSent.source.forAlice fun v =>
      if v.messages = [[], []] then 0 else bitSign (sometimesSent.outA v) := fun f => by
    simp [Source.forAlice, ProtocolWithInputs.ex_views, sometimesSent, tapes, ex_unif_F2, ProtocolWithInputs.history]
    ring
  have bob : IsCondMean sometimesSent.source.forBob fun v =>
      if v.messages = [[], []] then 0 else bitSign (sometimesSent.outB v) := fun f => by
    simp [Source.forBob, ProtocolWithInputs.ex_views, sometimesSent, tapes, ex_unif_F2, ProtocolWithInputs.history]
    ring
  rw [alice.adv₂_eq, bob.adv₂_eq]
  norm_num [Source.correlation, Source.forAlice, Source.forBob, ProtocolWithInputs.ex_views, sometimesSent, tapes,
    ex_unif_F2, ProtocolWithInputs.history]

/-- A key agreement is trivial, with the key as the common value (Section 5). -/
theorem isTrivialOn_of_agree {n : ℕ} {π : ℕ → Protocol (Fin n) (Fin n)} (hπ : IsPPT π)
    (agree : ∀ κ, ∀ v ∈ ((π κ).views () ()).support, (π κ).outA v.1 = (π κ).outB v.2) (J : Set ℕ) : IsTrivialOn J 0 π := by
  refine ⟨n, fun κ v => .pure ((π κ).outA v), fun κ v => .pure ((π κ).outB v), by efficient [hπ.outA.call],
    by efficient [hπ.outB.call],
    fun κ _ => ((π κ).views () ()).ex_le_const_support fun v hv => by simp [Law.ex_prod, agree κ v hv],
    ⟨.pure, fun D _ => .of_forall fun κ => ?_⟩, ⟨.pure, fun D _ => .of_forall fun κ => ?_⟩⟩
  all_goals exact abs_nonpos_iff.2 <| sub_eq_zero.2 <|
    ((π κ).views () ()).ex_congr_support fun v hv => by simp [agree κ v hv]

/-- If Alice can compute Bob's bit, as after a key agreement, then Bob knows her estimate. -/
theorem bobKnows_of_computes {π : ℕ → Protocol Unit F2} (hπ : IsPPT π) {X : ℕ → View Unit → F2} (hX : Efficient X)
    (computes : ∀ κ, ∀ v ∈ ((π κ).views () ()).support, X κ v.1 = (π κ).outB v.2) (J : Set ℕ) :
    BobKnowsAlicesEstimate J 0 π := by
  refine ⟨.ofBit hX, .ofBit hπ.outB, fun f' => .of_forall fun κ => ?_, fun κ _ => ?_⟩
  · refine le_trans (((π κ).views () ()).ex_le_const_support fun v hv => ?_) (le_of_le_of_eq
      (Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _) (add_zero _).symm)
    simp [Predictor.ofBit, Predictor.ofTest, computes κ v hv]
  · refine ((π κ).views () ()).ex_le_const_support fun v hv => ?_
    simp [Predictor.ofBit, Predictor.ofTest, Law.ex_prod, computes κ v hv]

/-- It does not matter which nearly best estimate Alice uses: Bob's `g` is close to all of them. -/
theorem bobKnows_every_estimate {π : ℕ → Protocol Unit F2} {J : Set ℕ} {δ : ℝ} (h : BobKnowsAlicesEstimate J δ π) :
    ∃ g : Predictor (View Unit), ∀ f : Predictor (View Unit), NearlyBest J δ (fun κ => (π κ).source.forAlice) f →
      ∀ᶠ κ in along J, ((π κ).results (f.run κ) (g.run κ)).ex (fun t => (t.1.val - t.2.val : ℝ) ^ 2) ≤ 10 * δ := by
  obtain ⟨f₀, g, best₀, close⟩ := h
  refine ⟨g, fun f best => ?_⟩
  let middle : Predictor (View Unit) :=
    ⟨fun κ v => (f.run κ v).bind fun t => (f₀.run κ v).map fun t₀ => .clip ((t.val + t₀.val) / 2), by efficient⟩
  filter_upwards [best middle, best₀ middle, eventually_mem_along] with κ best best₀ hκ
  have close := close κ hκ
  have each (y : F2) (t t₀ u : Estimate) : (t.val - u.val : ℝ) ^ 2 +
      8 * (bitSign y - (Estimate.clip ((t.val + t₀.val) / 2)).val) ^ 2 ≤
      4 * (bitSign y - t.val) ^ 2 + 4 * (bitSign y - t₀.val) ^ 2 + 2 * (t₀.val - u.val : ℝ) ^ 2 := by
    rw [Estimate.cast_clip_of_abs_le (by
      push_cast
      exact abs_le.2 ⟨by linarith [(abs_le.1 t.abs_cast_le).1, (abs_le.1 t₀.abs_cast_le).1],
        by linarith [(abs_le.1 t.abs_cast_le).2, (abs_le.1 t₀.abs_cast_le).2]⟩)]
    push_cast
    nlinarith [sq_nonneg (t.val - 2 * t₀.val + u.val : ℝ)]
  have mean := ((π κ).views () ()).ex_mono fun v => (f.run κ v.1).ex_mono fun t => (f₀.run κ v.1).ex_mono fun t₀ =>
    (g.run κ v.2).ex_mono fun u => each ((π κ).outB v.2) t t₀ u
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul] at mean
  simp only [middle, Predictor.error, Predictor.ex, ProtocolWithInputs.results, Source.forAlice, Law.ex_map, Law.ex_bind,
    Law.ex_prod] at best best₀ close ⊢
  linarith

/-- Privacy limits the accuracy to `e^ε / (e^ε + 1)`, with or without OT. So a protocol that reveals an input is not private. -/
theorem le_of_privatelyComputable {ℓ : ℕ} {φ : Str ℓ → Str ℓ → F2} {ε ρ : ℝ} (h : PrivatelyComputable φ ε ρ)
    {x y y' : Str ℓ} (near : Neighbors y y') (ne : φ x y ≠ φ x y') : ρ ≤ Real.exp ε / (Real.exp ε + 1) := by
  obtain ⟨π, hπ, h⟩ := h
  obtain ⟨negl, negligible, within⟩ := h.alice x y y' near (fun κ v => .pure ((π κ).outA v + φ x y + 1))
    (by efficient [hπ.outA.call])
  have pos := Real.exp_pos ε
  rw [le_div_iff₀ (by positivity)]
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨κ, small, right, right'⟩ :=
    (((negligible 0).eventually_le_const hη).and ((h.accurate x y).and (h.accurate x y'))).exists
  have accepts (y'' : Str ℓ) : ((((π κ).views x y'').map Prod.fst).bind fun v => .pure ((π κ).outA v + φ x y + 1)).pr
      (· = 1) = ((π κ).views x y'').pr fun v => (π κ).outA v.1 = φ x y :=
    Law.pr_congr ((π κ).views x y'') fun v => by
      generalize (π κ).outA v.1 = a, φ x y = b
      decide +revert
  have wrong : (((π κ).views x y').pr fun v => (π κ).outA v.1 = φ x y) ≤ 1 - ρ :=
    (Law.pr_mono _ fun v same (other : (π κ).outA v.1 = φ x y') => ne (same.symm.trans other)).trans
      ((Law.pr_not _ _).trans_le (by linarith))
  have := within κ
  rw [accepts, accepts] at this
  rw [pow_zero, one_mul] at small
  nlinarith [mul_le_mul_of_nonneg_left wrong pos.le]

/-- Two bits can agree 83% of the time while neither party is ever more than 90% sure of the other's. -/
theorem exists_eightyThree : ∃ S : Source F2 F2, S.AtMostSure 0.9 ∧ S.agreement = 0.83 := by
  obtain ⟨S, channel⟩ := exists_unfairChannel (γ := 0.1) (δ := 0.17) (by norm_num) (by norm_num) (by norm_num)
  rw [show (0.9 : ℝ) = 1 - 0.1 by norm_num]
  exact ⟨S, channel.atMostSure, (channel.agreement_eq (by norm_num) (by norm_num)).trans (by norm_num)⟩

/-- The three accuracies at the privacy factor `9` (Section 6.3). -/
theorem accuracies_at_nine :
    xorAccuracy 9 = 0.82 ∧ andAccuracy 9 = 0.828 ∧ 0.862 < nearlyBestAccuracy 9 ∧ nearlyBestAccuracy 9 < 0.863 := by
  norm_num [xorAccuracy, andAccuracy, nearlyBestAccuracy]

end OTThreshold.Sanity
