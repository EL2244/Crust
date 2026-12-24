import OTThreshold.Background.Hidden
import OTThreshold.Definitions.Advice

/-! # Uniform attackers are those with empty advice

The threshold for protocols is proved once, against any set of advice. The lemmas here deduce the uniform case. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography

variable {I : Set ℕ}

abbrev noAdvice : Set (ℕ → Advice) := {fun _ => []}

/-- The predictor `f`, run with empty advice. -/
def Predictor.unadvised {V : Type} [Coded V] (f : Predictor (V × Advice)) : Predictor V :=
  ⟨fun κ v => f.run κ (v, []), by efficient⟩

/-- An attacker may ignore its advice. -/
theorem IsOTOn.of_withAdvice {S : ℕ → Source Sent Received} [∀ κ, Coded (S κ).ViewA] [∀ κ, Coded (S κ).ViewB]
    {z : ℕ → Advice} (ot : IsOTOn I fun κ => (S κ).withAdvice (z κ)) : IsOTOn I S where
  sender := ot.sender.map (g := fun _ v => v.1) (efficient_iff.2 PTime.var.fst)
  receiver := ot.receiver.map (g := fun _ v => (v.1.1, v.2)) (efficient_iff.2 (PTime.var.fst.fst.pair PTime.var.snd))
  error := ot.error

theorem OTExistsAgainst.otExistsOn (h : OTExistsAgainst noAdvice I) : OTExistsOn I :=
  let ⟨π, hπ, ot⟩ := h
  ⟨π, hπ, (ot _ rfl).of_withAdvice⟩

end OTThreshold
