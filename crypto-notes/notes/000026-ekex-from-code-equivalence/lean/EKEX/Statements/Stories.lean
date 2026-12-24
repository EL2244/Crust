import EKEX.Definitions.Parameters

/-! # Who chose the number?

The idea of the protocol, as the paper's first part tells it. The boxes hold certain numbers, these numbers fit both stories
equally well, and the final test keeps the runs in which the parties told the same story. -/

noncomputable section
namespace EKEX

section numbers
open Matrix
variable {last : ℕ} (alice bob : Secrets last)

/-- The number in Bob's answer of round `r`, if the box that he received holds `v`. -/
def answered (r : ℕ) (v : Value) : Value := bob.bobScript.turn r *ᵥ v + bob.bobScript.shift r

/-- The number in Alice's box of each round. A blank first box has none, and is deemed to have the one that she would have relayed. -/
def committed : ℕ → Value
  | 0 => if alice.aliceScript.relays 0 then bob.η (last + 1) - Λ alice.ξ last else alice.aliceScript.value 0
  | r + 1 =>
    if alice.aliceScript.relays (r + 1) then answered bob r (committed r) + alice.aliceScript.value (r + 1)
    else alice.aliceScript.value (r + 1)

/-- The numbers in Bob's two cosets, if the last box holds `v`. -/
def inCosets (v : Value) : (Fin 2 → F) × (Fin 2 → F) :=
  if bob.1 then ((bob.η 1).first, v.second - (bob.η 1).second) else (v.first, -(2⁻¹ : F) • (bob.η 0).second)

/-- All numbers of a run. -/
def numbersInBoxes : (Fin (last + 1) → Value) × (Fin last → Value) × (Fin 2 → F) × (Fin 2 → F) :=
  let x := committed alice bob
  (fun r => x r, fun r => answered bob r (x r), inCosets bob (x last))

end numbers

/-- **The boxes hold these numbers.** Each has an opening with that value, and with signs on its unmarked coordinates.
The exceptions are a blank first box and Bob's answer to it, whose numbers are only deemed. The three parts are about Alice's
commitments, Bob's answers and Bob's cosets. -/
def BoxesHoldNumbers : Prop :=
  (∀ alice bob : Fin eKEX.V → Secrets eKEX.last, ∀ r ≤ eKEX.last,
    ∀ s ∈ (eKEX.schedule.rounds eKEX.degree (fun i => (alice i).aliceScript) (fun i => (bob i).bobScript) r).support,
      ∀ i, ¬(r = 0 ∧ (alice i).aliceScript.relays 0) → ∃ w, opening (committed (alice i) (bob i) r) w ∈ (s i).offer.2.coset) ∧
  (∀ (bob : Secrets eKEX.last) r B v w, opening v w ∈ Commitment.coset B →
    ∀ m ∈ (eKEX.schedule.reply r bob.bobScript B).support, ∃ z ∈ m.commitment.coset,
      (∀ k, z (.inr (.inl k)) = answered bob r v k) ∧ ∀ j : Fin _, eKEX.schedule.joined r ≤ j → ∃ b, z (.inr (.inr j)) = sign b) ∧
  ∀ (bob : Secrets eKEX.last) (B : Commitment 37 (eKEX.schedule.Coord eKEX.last)) v w, opening v w ∈ B.coset →
    ∀ c own, (c, own) ∈ (bobCosets bob B).support →
      (∃ u w', representative c.code (opening (threePairs (inCosets bob v).1 0 u) w') = c.member false) ∧
      ∃ u w', representative c.code (opening (threePairs 0 (inCosets bob v).2 u) w') = c.member true

/-- **The two stories.** Every sequence of numbers is exactly as likely when both coins are 0 as when both are 1. -/
def StoriesAgree : Prop :=
  (law fun drawn : _ × _ => numbersInBoxes (last := eKEX.last) (false, drawn.1) (false, drawn.2)) =
    law fun drawn : _ × _ => numbersInBoxes (true, drawn.1) (true, drawn.2)

/-- **The test.** Almost half of all runs are kept with equal coins, and almost none with different coins. -/
def KeptRunsAgree : Prop :=
  ∀ swap i, 0.498 ≤ ((eKEX.protocol swap).batch.pr fun B => B.kept i ∧ B.alice i = B.bob i) ∧
    ((eKEX.protocol swap).batch.pr fun B => B.kept i ∧ B.alice i ≠ B.bob i) ≤ 0.0012

end EKEX
