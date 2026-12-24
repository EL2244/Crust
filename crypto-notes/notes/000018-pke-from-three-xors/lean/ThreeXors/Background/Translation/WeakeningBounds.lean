import Mathlib
import ThreeXors.Definitions.Quantum

/-! Circuit size, advantage and probability, as in `ThreeXors.Definitions`, are monotone in their bounds. -/

namespace Adversaries
open ThreeXors

/-- A larger event has at least the probability of a smaller one. -/
theorem prob_le {Ω : Type} (l : List Ω) {E E' : Ω → Prop} (h : ∀ ω, E ω → E' ω) : prob l E ≤ prob l E' :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 (l.monotone_filter_right (by simpa using h)).length_le) (Nat.cast_nonneg _)

/-- A bound on the probability that two conditions do not both hold remains true when the second is weakened. -/
theorem prob_not {Ω : Type} {l : List Ω} {K E E' : Ω → Prop} {q : Rat} (h : prob l (fun w => ¬(K w ∧ E' w)) ≤ q)
    (i : ∀ w, E' w → E w) : prob l (fun w => ¬(K w ∧ E w)) ≤ q :=
  (prob_le l fun w => mt (And.imp_right (i w))).trans h

end Adversaries

namespace Quantum
open ThreeXors

/-- A bound on the circuit size may be increased. -/
theorem working_hasCircuit_mono {ι κ : Type} {f : Bits ι → Bits κ} {a b : Nat} (h : HasCircuit f a) (le : a ≤ b) :
    HasCircuit f b :=
  let ⟨s, hs, r⟩ := h; ⟨s, Nat.le_trans hs le, r⟩

/-- Two numbers within 1/T of each other are within 1/S, for 0 < S ≤ T. -/
theorem close_mono {p q : Rat} {S T : Nat} (h : Close p q T) (pos : 0 < S) (le : S ≤ T) : Close p q S :=
  have : 1 / (T : ℚ) ≤ 1 / S := one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 le)
  ⟨h.1.trans this, h.2.trans this⟩

end Quantum
