import OTThreshold.Background.Executions
import OTThreshold.Background.Hidden

/-! # After an OT, Bob does not know Alice's estimate

Let Bob be the receiver of a random OT, and let him output the bit that he received. If Alice's two bits are equal she knows
his, and otherwise she has no idea. He cannot tell which is the case. This is Rabin's channel.

So Alice has an estimate with mean-square error `1 / 2`. But since his choice is hidden, any estimate of hers is as well
correlated with the other bit as with Bob's. If he can compute it, then it is correlated with neither, and its error is
`1`. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography Filter

/-- The parties run an OT, and Bob outputs the bit that he received. -/
def ProtocolWithInputs.asRabin (π : Protocol Sent Received) : Protocol Unit F2 :=
  { π with outA := fun _ => (), outB := fun v => (π.outB v).2 }

theorem ProtocolWithInputs.views_asRabin (π : Protocol Sent Received) : π.asRabin.views () () = π.views () () := by
  rw [views, π.history_congr π.asRabin rfl rfl]
  rfl

variable {π : ℕ → Protocol Sent Received} {I J : Set ℕ}

theorem IsPPT.asRabin (hπ : IsPPT π) : IsPPT fun κ => (π κ).asRabin :=
  { hπ with outA := efficient_iff.2 (.const ()), outB := efficient_iff.2 (efficient_iff.1 hπ.outB).snd }

namespace Headline

/-- Alice's estimate of the bit that Bob received. -/
def rabinEstimate (m : Sent) : Estimate := if m 0 = m 1 then .ofBit (m 0) else .clip 0

/-- If her two bits differ, an estimate `t` of the bit that Bob received is one of his choice. -/
def choiceEstimate (m : Sent) (t : Estimate) : Estimate := .clip (if m 0 = m 1 then 0 else if m 0 = 0 then t.val else -t.val)

/-- The argument for one execution, in which Alice's estimate is `t` and Bob's copy of it is `u`. The last four terms have
negligible means, because the OT is secure and correct. -/
theorem rabin_inequality (m : Sent) (c bit : F2) (t u : Estimate) :
    (bitSign bit - (rabinEstimate m).val) ^ 2 + 1 / 4 ≤ (bitSign bit - t.val) ^ 2 + 4 * (t.val - u.val : ℝ) ^ 2 +
      4 * (bitSign c * (choiceEstimate m t).val) + 2 * (bitSign (m (1 - c)) * u.val) +
      bitSign (m (1 - c)) * (Estimate.ofBit (1 + m c)).val / 2 + 8 * if bit ≠ m c then 1 else 0 := by
  obtain ⟨lo, hi⟩ := abs_le.1 t.abs_cast_le
  have above := sq_nonneg (t.val - u.val + 1 / 4 : ℝ)
  have below := sq_nonneg (t.val - u.val - 1 / 4 : ℝ)
  rw [choiceEstimate, Estimate.cast_clip_of_abs_le (by split_ifs <;> simp [t.abs_cast_le])]
  rcases F2.eq_zero_or_one c with rfl | rfl <;> rcases F2.eq_zero_or_one bit with rfl | rfl <;>
    rcases F2.eq_zero_or_one (m 0) with h₀ | h₀ <;> rcases F2.eq_zero_or_one (m 1) with h₁ | h₁ <;>
    simp [rabinEstimate, Estimate.cast_clip, bitSign_add, h₀, h₁] <;> linarith [sq_nonneg (t.val : ℝ)]

end Headline

open Headline in
theorem IsOTOn.not_bobKnows (ot : IsOTOn I fun κ => (π κ).source) (hπ : IsPPT π) (sub : J ⊆ I) (hJ : J.Infinite) :
    ¬BobKnowsAlicesEstimate J (1 / 100) fun κ => (π κ).asRabin := by
  rintro ⟨f, g, best, close⟩
  have pos : (0 : ℝ) < 1 / 100 := by norm_num
  have best := best ⟨fun κ v => .pure (rabinEstimate ((π κ).outA v)), by efficient [ptime_table rabinEstimate, hπ.outA.call]⟩
  have sender := ot.isWeakOTOn.sender
    ⟨fun κ v => (f.run κ v).map fun t => choiceEstimate ((π κ).outA v) t, by unfold choiceEstimate; efficient [hπ.outA.call]⟩
  have copy := ot.isWeakOTOn.receiver ⟨fun κ v => g.run κ v.1, by efficient⟩
  have opposite := ot.isWeakOTOn.receiver ⟨fun _ v => .pure (.ofBit (1 + v.2)), by efficient⟩
  obtain ⟨κ, hκ, best, sender, copy, opposite, correct⟩ := exists_of_eventually hJ <| best.and <| along_mono sub <|
    (sender.eventually_le pos).and <| (copy.eventually_le pos).and <| (opposite.eventually_le pos).and <|
    ot.error.eventually_le pos
  have close := close κ hκ
  have mean := ((π κ).views () ()).ex_mono fun v => (f.run κ v.1).ex_mono fun t => (g.run κ v.2).ex_mono fun u =>
    rabin_inequality ((π κ).outA v.1) ((π κ).outB v.2).1 ((π κ).outB v.2).2 t u
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_div_const] at mean
  simp only [Predictor.error, Predictor.ex, ProtocolWithInputs.results, ProtocolWithInputs.views_asRabin, Source.forAlice,
    Source.forSender, Source.forReceiver, Source.error, Source.outputs, Law.pr_eq, Law.ex_map, Law.ex_bind, Law.ex_prod,
    Law.ex_pure, Law.ex_const_mul] at best close sender copy opposite correct
  simp only [ProtocolWithInputs.asRabin] at best
  linarith

end OTThreshold
