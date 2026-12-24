import EKEX.Definitions.Session

/-! # An implementation that two parties can run

Security is proved for every admissible implementation, however its batches are computed. For the claim that eKEX can be run we ask
for more: each party computes its messages, and its result, from its own coins and the bits that have been sent. -/

noncomputable section
namespace EKEX
open Complexity

/-- A Boolean circuit of `s` gates computes `f x` from `known x`. -/
def ComputedFrom {Ω α β : Type} [Bits α] [Bits β] (s : ℕ) (known : Ω → α) (f : Ω → β) : Prop :=
  ∃ circuit : α → β, HasCirc circuit s ∧ ∀ x, circuit (known x) = f x

def Outcome.batch {P : Protocol} {length : ℕ} : Outcome P length → Option (Batch P.Messages P.runs)
  | .completed B => some B
  | .stopped _ => none

namespace Implementation
variable {P : Protocol} (I : Implementation P)

/-- The bits that are sent for a batch. -/
def sent : Outcome P I.length → Fin I.length → Bool
  | .completed B => I.encode B.messages
  | .stopped bits => bits

/-- A batch is a conversation of `turns` messages, of which Alice sends the even ones and Bob the odd ones. Afterwards each party knows
whether the batch was completed, which runs were kept, and its own bits, and Bob knows the salt. Each of these computations takes `s`
gates. What remains of a session is the hashing in `derive`. -/
def TwoParty (turns s : ℕ) : Prop :=
  ∃ turn : Fin I.length → Fin turns, ∀ l : Fin 8,
    let outcome (coins : Coins × Coins) := (I.play coins).1 l
    let before (t : ℕ) coins (i : Fin I.length) : Bool := (turn i).val < t && I.sent (outcome coins) i
    (∀ t < turns, ComputedFrom s (fun coins => (if t % 2 = 0 then coins.1 else coins.2, before t coins)) (before (t + 1))) ∧
    ComputedFrom s (fun coins => (coins.1, before turns coins)) (fun coins => (outcome coins).batch.map fun B => (B.kept, B.alice)) ∧
    ComputedFrom s (fun coins => (coins.2, before turns coins)) (fun coins => (outcome coins).batch.map fun B => (B.kept, B.bob)) ∧
    ComputedFrom s Prod.snd fun coins => (I.play coins).2 l

/-- The circuits of `TwoParty` get the coins for free, but each block costs a query to the hash function. For all eight batches, each party
needs only `q` blocks, at fixed values of the counter. The others may be replaced by zeros. -/
def FewQueries (q : ℕ) : Prop :=
  ∃ hers his : Finset (Fin 574 → Bool), hers.card ≤ q ∧ his.card ≤ q ∧
    ∀ c c' : Coins × Coins, (∀ k ∈ hers, c.1 k = c'.1 k) → (∀ k ∈ his, c.2 k = c'.2 k) → I.play c = I.play c'

/-- A circuit of `s` gates recovers all messages of a completed batch from the bits that were sent. -/
def Decodable (s : ℕ) : Prop :=
  ∃ decode, HasCirc decode s ∧ ∀ coins l B, (I.play coins).1 l = .completed B → decode (I.encode B.messages) = wiresOf B.messages

/-- The mean number of bytes in a session. -/
def meanBytes : ℝ := I.randomSession.ex fun R => R.records.length * len I.Record / 8

end Implementation
end EKEX
