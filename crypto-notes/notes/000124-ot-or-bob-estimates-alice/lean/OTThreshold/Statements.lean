import OTThreshold.Definitions.Advice

/-!
# Without oblivious transfer, Bob knows what Alice has learned

The headline, and then the results of the paper in its order. Every real parameter is a constant: it is chosen before `κ`.
-/

noncomputable section
namespace OTThreshold
open Complexity Filter
open Cryptography (Str)

/-! ## The headline -/

/-- **Either Bob can compute Alice's estimate, or the protocol can be turned into OT** (the abstract, and Section 5). In the
second case a new output for Alice takes the protocol past the threshold, and an amplifier that works for all sources with
the same parameters makes an OT of its executions. -/
def BobKnowsOrPastThreshold : Prop :=
  ∀ π : ℕ → Protocol Unit F2, IsPPT π → ∀ δ : ℝ, 0 < δ → Often fun J =>
    BobKnowsAlicesEstimate J δ π ∨
    ∃ (n : ℕ → ℕ) (out : ℕ → View Unit → F2) (α a b : ℝ) (Amp : Amplifier F2 F2),
      let π' κ := (π κ).withNewOutput (n κ) (out κ)
      IsPPT π' ∧ √(a * b) < α ∧ HasParametersOn J π' α a b ∧
        Amp.WorksAt α a b ∧ IsOTOn J fun κ => Amp.run κ (π' κ).source

/-- **Without OT, Bob knows what Alice has learned,** and only without it. -/
def WithoutOTBobKnows : Prop :=
  ¬IoOTExists ↔ ∀ π : ℕ → Protocol Unit F2, IsPPT π → ∀ δ : ℝ, 0 < δ → Often fun J => BobKnowsAlicesEstimate J δ π

/-! ## The threshold for sources -/

/-- **Plain communication** (equation 2.1, and Lemma 9.4 for the transcript). Between parties of unlimited power, every
protocol has `α ≤ √(ab)`, and none is a weak OT with `p + q + 2ε < 1`. -/
def PlainCommunication : Prop :=
  (∀ π : Protocol F2 F2, π.source.correlation ≤ √(adv₂ π.source.forAlice * adv₂ π.source.forBob)) ∧
  ∀ (π : Protocol Sent Received) (p q ε : ℝ), π.source.IsWeakOT p q ε → 1 ≤ p + q + 2 * ε

/-- **The threshold for sources** (Theorem 10.1). If `α > √(ab)`, then one PPT protocol with `O(log κ)` messages makes an OT
from the outputs of any source with these parameters. -/
def ThresholdForSources : Prop :=
  ∀ α a b : ℝ, 0 < a → 0 < b → √(a * b) < α →
    ∃ Amp : Amplifier F2 F2, Amp.WorksAt α a b ∧ ∃ c : ℕ, ∀ κ, (Amp.protocol κ).rounds ≤ c * Nat.log2 κ + c

/-- **The threshold is exact** (Section 10.4). Two noisy copies of a public coin have `α = √(ab)`, and do not give OT. -/
def ThresholdIsExact : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
    let S := noisyCopies ((1 - √b) / 2) ((1 - √a) / 2)
    adv₂ S.forAlice = a ∧ adv₂ S.forBob = b ∧ S.correlation = √(a * b) ∧ ¬S.GivesOT

/-- **82% is free, and 83% gives OT** (Section 2). Let neither party ever be more than 90% sure of the other's bit. Copies of
a public coin agree 82% of the time, plain communication does no better, and anything higher gives OT. -/
def EightyTwoPercent : Prop :=
  ((noisyCopies 0.1 0.1).AtMostSure 0.9 ∧ (noisyCopies 0.1 0.1).agreement = 0.82) ∧
  (∀ π : Protocol F2 F2, π.source.AtMostSure 0.9 → π.source.agreement ≤ 0.82) ∧
  ∀ S : Source F2 F2, S.AtMostSure 0.9 → 0.82 < S.agreement → S.GivesOT

/-- **Rabin's channel** is past the threshold (Table 2). -/
def RabinsChannel : Prop :=
  rabinChannel.correlation = 1 / 2 ∧ adv₂ rabinChannel.forAlice = 1 / 2 ∧ adv₂ rabinChannel.forBob = 1 / 4 ∧
    rabinChannel.GivesOT

/-- **Passive unfair noisy channels** (Corollary 10.7, and its converse). Whatever the form of the side information, the
channel gives OT exactly when `δ < 2γ(1 - γ)`. -/
def UnfairChannels : Prop :=
  ∀ γ δ : ℝ, 0 < γ → γ ≤ δ → δ < 1 / 2 → ∀ S : Source F2 F2, S.IsUnfairChannel γ δ → (S.GivesOT ↔ δ < 2 * γ * (1 - γ))

/-! ## The threshold for protocols -/

/-- **The threshold for protocols** (Theorem 11.1). -/
def ThresholdForProtocols : Prop :=
  ∀ π : ℕ → Protocol F2 F2, IsPPT π → ∀ I : Set ℕ, IsPastThresholdOn I π → OTExistsOn I

/-- **The OT is the amplifier, run on executions of the protocol** (the sentence after Theorem 11.1, and Remark 11.2). Any
amplifier will do that works for sources with a little room `γ` to spare. Attackers may have the advice `z` if the two bounds
hold for predictors that have it. No advice gives uniform attackers, and all advice of polynomial length gives circuits. -/
def AmplifiersWorkOnProtocols : Prop :=
  ∀ (Amp : Amplifier F2 F2) (α a b γ : ℝ), 0 < γ → Amp.WorksAt (α - γ) (a + γ) (b + γ) →
    ∀ π : ℕ → Protocol F2 F2, IsPPT π → ∀ (I : Set ℕ) (z : ℕ → Advice),
      (∀ᶠ κ in along I, α ≤ (π κ).source.correlation) →
      Adv₂LE (V := View Unit × Advice) I (fun κ => ((π κ).source.withAdvice (z κ)).forAlice) a →
      Adv₂LE (V := View Unit × Advice) I (fun κ => ((π κ).source.withAdvice (z κ)).forBob) b →
      IsOTOn I fun κ => (Amp.run κ (π κ).source).withAdvice (z κ)

/-! ## The dichotomy -/

/-- **A forecast that both parties can compute** (Theorem 12.1). Without io-OT, Alice has a forecast of Bob's sign, with
finitely many values, that Bob nearly always finds exactly and whose error is uncorrelated with all that she can compute. -/
def CommonForecast : Prop :=
  ¬IoOTExists → ∀ π : ℕ → Protocol Unit F2, IsPPT π → ∀ δ : ℝ, 0 < δ → Often fun J =>
    ∃ (FA FB : Predictor (View Unit)) (values : Finset Estimate),
      (∀ κ v, (FA.run κ v).support ⊆ values ∧ (FB.run κ v).support ⊆ values) ∧
      (∀ κ ∈ J, ((π κ).results (FA.run κ) (FB.run κ)).pr (fun t => t.1 ≠ t.2) ≤ δ) ∧
      ∀ T : Predictor (View Unit × Estimate), ∀ᶠ κ in along J,
        |(π κ).source.forAlice.ex fun (v, y) => (FA.run κ v).ex fun t => (T.run κ (v, t)).ex fun u =>
          (bitSign y - t.val) * u.val| ≤ δ

/-- Every efficient protocol with outputs of constant length is often as trivial as one likes. -/
def AllProtocolsTrivial : Prop :=
  ∀ (X Y : Type) [Coded X] [Coded Y] [Finite X] [Finite Y] (π : ℕ → Protocol X Y), IsPPT π →
    ∀ δ : ℝ, 0 < δ → Often fun J => IsTrivialOn J δ π

/-- **The dichotomy** (Theorem 12.4). Exactly one of the two holds. -/
def Dichotomy : Prop := ¬IoOTExists ↔ AllProtocolsTrivial

/-! ## Three tasks that need OT -/

/-- **Weak OT** (Theorem 12.7). -/
def WeakOTNeedsOT : Prop :=
  ∀ (π : ℕ → Protocol Sent Received) (I : Set ℕ) (p q ε : ℝ), IsPPT π → I.Infinite → IsWeakOTOn I π p q ε →
    p + q + 2 * ε < 1 → IoOTExists

/-- That bound is exact (Section 6.2). Above it, one fixed protocol is a weak OT, even against unlimited parties. -/
def WeakOTForFree : Prop :=
  ∀ p q ε : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ ε → 1 < p + q + 2 * ε → ∃ π : Protocol Sent Received,
    IsPPT (fun _ => π) ∧ IsWeakOTOn Set.univ (fun _ => π) p q ε ∧ π.source.IsWeakOT p q ε

/-- **Coin tossing** with a constant number `R` of messages (Theorem 13.2). -/
def FairCoinTossNeedsOT : Prop := ∀ R : ℕ, 0 < R → FairCoinTossExists R (1 / (250 * √R)) → IoOTExists

/-- **Amplifying a weak OT from its outputs** (Theorem 14.1 (i)), for sources and for protocols. -/
def WeakOTFromOutputs : Prop :=
  ∀ p q ε : ℝ, 0 ≤ p → 0 ≤ q → p + q < 1 → √(q * (1 - p)) + √(p * (1 - q)) < 1 - 2 * ε →
    (∃ Amp : Amplifier Sent Received, ∀ (κ : ℕ) (S : Source Sent Received), S.IsWeakOT p q ε →
      (Amp.run κ S).IsWeakOT (1 / 2 ^ κ) (1 / 2 ^ κ) (1 / 2 ^ κ)) ∧
    ∀ π, IsPPT π → ∀ I, IsWeakOTOn I π p q ε → OTExistsOn I

/-- **A weak OT whose outputs are useless** (Theorem 14.1 (ii)), even to a protocol that is not efficient and has samples in
both directions. As Remark 14.3 says, this is for weak OT in which the sender is not told of errors. -/
def UselessOutputs : Prop :=
  ∀ p q ε : ℝ, 0 ≤ p → 0 ≤ q → p + q < 1 → 1 - 2 * ε ≤ √(q * (1 - p)) + p →
    ∃ S : Source Sent Received, S.IsWeakOT p q ε ∧
      ∀ (N : ℕ) (π : ProtocolWithInputs (List (Sent × Received)) (List (Received × Sent)) Sent Received),
        ¬(π.onSamples N S.bothWays).IsWeakOT 0.1 0.1 0.1

/-- **Differentially private computation** (Theorem 15.2). -/
def PrivacyNeedsOT : Prop :=
  ∀ ε ρ : ℝ, 0 < ε →
    (xorAccuracy (Real.exp ε) < ρ → PrivatelyComputable XOR ε ρ → OTExists) ∧
    ∀ (ℓ : ℕ) (φ : Str ℓ → Str ℓ → F2), DependsOnBoth φ → PrivatelyComputable φ ε ρ →
      (andAccuracy (Real.exp ε) < ρ → IoOTExists) ∧ (nearlyBestAccuracy (Real.exp ε) < ρ → OTExists)

/-- The bounds for XOR and AND are exact: any smaller accuracy needs no assumption (Section 6.3). -/
def PrivacyForFree : Prop :=
  ∀ ε ρ : ℝ, 0 < ε →
    (ρ < xorAccuracy (Real.exp ε) → PrivatelyComputable XOR ε ρ) ∧
    (ρ < andAccuracy (Real.exp ε) → PrivatelyComputable AND ε ρ)

/-! ## Security against circuits carries over (Remark 11.2) -/

/-- Theorem 11.1, for attackers with advice. -/
def ThresholdAgainstAdvice : Prop :=
  ∀ π : ℕ → Protocol F2 F2, IsPPT π → ∀ (Z : Set (ℕ → Advice)) (I : Set ℕ) (α a b : ℝ), √(a * b) < α →
    (∀ᶠ κ in along I, α ≤ (π κ).source.correlation) →
    (∀ z ∈ Z, Adv₂LE (V := View Unit × Advice) I (fun κ => ((π κ).source.withAdvice (z κ)).forAlice) a) →
    (∀ z ∈ Z, Adv₂LE (V := View Unit × Advice) I (fun κ => ((π κ).source.withAdvice (z κ)).forBob) b) →
    OTExistsAgainst Z I

/-- Theorem 14.1 (i), for attackers with advice. -/
def WeakOTAgainstAdvice : Prop :=
  ∀ p q ε : ℝ, 0 ≤ p → 0 ≤ q → p + q < 1 → √(q * (1 - p)) + √(p * (1 - q)) < 1 - 2 * ε →
    ∀ Z I, WeakOTExistsAgainst Z I p q ε → OTExistsAgainst Z I

/-- Theorem 15.2 (i), for attackers with advice. -/
def PrivacyAgainstAdvice : Prop :=
  ∀ ε ρ : ℝ, 0 < ε → ∀ Z,
    (xorAccuracy (Real.exp ε) < ρ → PrivatelyComputableAgainst Z XOR ε ρ → OTExistsAgainst Z Set.univ) ∧
    ∀ (ℓ : ℕ) (φ : Str ℓ → Str ℓ → F2), DependsOnBoth φ →
      nearlyBestAccuracy (Real.exp ε) < ρ → PrivatelyComputableAgainst Z φ ε ρ → OTExistsAgainst Z Set.univ

end OTThreshold
