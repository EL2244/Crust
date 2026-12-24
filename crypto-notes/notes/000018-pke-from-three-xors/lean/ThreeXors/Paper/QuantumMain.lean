import ThreeXors.Paper.Translation.GateLists
import ThreeXors.Paper.Translation.Quantum
import ThreeXors.PostQuantum

/-! # Proofs of the quantum theorems

The mathematics is in `ThreeXors.PostQuantum`. Here its three theorems are translated into the terms of the statements. -/

namespace ThreeXors.Paper
open Complexity Cryptography

theorem quantum_theorems_in_full : QuantumTheoremsInFull := by
  intro G advice ⟨contains, unitary⟩ η hη
  have gates : PostQuantum.IsUniversal G := ⟨unitary, contains⟩
  have conclude {A B : Prop}
      (h : (A → PostQuantum.PolynomialConclusions G advice) ∧ (B → PostQuantum.SubexponentialConclusions G advice)) :=
    h.imp (quantum_polynomial_conclusions ∘ ·) (quantum_subexponential_conclusions ∘ ·)
  constructor
  case fromOneWayness =>
    intro k P m balanced stretch
    have proved := PostQuantum.from_one_wayness G advice gates k P _ ((Bridges.isBalanced_iff P).2 balanced)
      stretch.at_powers_of_two η hη
    exact conclude (proved.at_levels quantum_oneWay)
  case fromLocalGenerators =>
    intro k d hd
    obtain ⟨e, he, proved⟩ := PostQuantum.from_local_generators G advice gates k d hd
    refine ⟨1 / e, by positivity, conclude (InFull.BothGive.at_levels proved (fun c => ?_) quantum_hintProblem)⟩
    obtain ⟨c', short⟩ := exists_short_index (V := quantumCircuits G advice) quantumCircuits_isNatural k d c
    exact ⟨c', fun _ generators => short generators⟩
  case fromPseudorandomness =>
    intro k d hd
    obtain ⟨e, he, proved⟩ := PostQuantum.from_pseudorandomness G advice gates k d hd
    exact ⟨1 / e, by positivity, fun P =>
      conclude ((proved P).at_levels (Attackers.GoldreichIsPseudorandom.on_strings · quantumCircuits_isNatural))⟩

/-- **If the function resists quantum circuits, then there are schemes that resist them too.** -/
theorem quantum_theorem : QuantumTheorem := by
  intro G advice admissible η hη k P m balanced stretch
  obtain ⟨polynomial, subexponential⟩ :=
    (quantum_theorems_in_full G advice admissible η hη).fromOneWayness k P m balanced stretch
  refine ⟨fun hard => (polynomial hard).1, fun hard => ?_⟩
  obtain ⟨encryption, -, -, obfuscator⟩ := subexponential hard
  exact ⟨encryption, obfuscator.for_gate_lists⟩

end ThreeXors.Paper
