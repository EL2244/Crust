import OTThreshold.Statements
import OTThreshold.Threshold.Efficiency
import OTThreshold.Threshold.Parameters

/-! # The threshold for sources (Theorem 10.1)

The protocol Amp is in `Threshold/Protocol`, and each of its stages has a file.

* `Ratios`: local noise and XOR make `a / α` and `b / α` tiny.
* `Clues`, `Leakage`, `Distillation`: the correlation is raised to a constant, which leaks only `√(a / α)` and `√(b / α)`.
* `CrepeauKilian`: this nearly binary symmetric channel gives a weak OT.
* `Reductions`: majority, R-Reduce and S-Reduce make it strong.

`Parameters` puts the stages together, and `Efficiency` shows that a PPT protocol carries them out. -/

namespace OTThreshold
open Complexity

variable {X Y : Type} [Coded X] [Coded Y] {F : Source X Y → Source F2 F2}

/-- Amp runs in polynomial time, since its depth is logarithmic. -/
theorem Amp.makes_ampAt (hF : Makes enc fun _ : ℕ => F) (N : LocalNoise) (c d : ℕ) :
    Makes enc fun κ S => ampAt N c d κ (F S) := by
  have log : PBound enc fun κ : ℕ => 2 ^ κ.log2 := PTime.self.pbound.two_pow_of_le_log 1 fun _ => (one_mul _).ge
  unfold ampAt votes digits
  exact makes_amp hF N (by ptime) (by ptime) (by ptime) (by ptime) <|
    ((log.mul (.const 2)).pow (d * c)).of_le fun κ => le_of_eq (by rw [← mul_assoc, pow_mul', pow_succ])

/-- The threshold for a source that the parties first make from the outputs of another. -/
theorem threshold_after [Finite X] [Finite Y] (hF : Makes enc fun _ : ℕ => F) {α a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (past : √(a * b) < α) : ∃ Amp : Amplifier X Y,
      (∀ (κ : ℕ) (S : Source X Y), α ≤ (F S).correlation →
        (Amp.run κ S).error ≤ 1 / 2 ^ κ ∧
        (adv₂ (F S).forAlice ≤ a → adv (Amp.run κ S).forSender ≤ 1 / 2 ^ κ) ∧
        (adv₂ (F S).forBob ≤ b → adv (Amp.run κ S).forReceiver ≤ 1 / 2 ^ κ)) ∧
      ∃ c : ℕ, ∀ κ, (Amp.protocol κ).rounds ≤ c * Nat.log2 κ + c := by
  obtain ⟨N, c, d, works⟩ := Amp.exists_ampAt ha hb past
  obtain ⟨Amp, rounds, carries_out⟩ := (Amp.makes_ampAt hF N c d).exists_amplifier
  refine ⟨Amp, fun κ S correlated => ?_, rounds, fun κ => (carries_out κ).1⟩
  obtain ⟨error, sender, receiver⟩ := works κ (F S) correlated
  have covers := (carries_out κ).2 S
  exact ⟨covers.error_eq.trans_le error, covers.sender_le.trans ∘ sender, covers.receiver_le.trans ∘ receiver⟩

theorem threshold_for_sources : ThresholdForSources := fun _ _ _ => threshold_after Makes.self

end OTThreshold
