import Shared.Quantum.Definitions.Queries
import Shared.Cryptography.Definitions.Queries

/-!
# Protocols between a quantum Alice and a classical Bob (Definition 7.1)

The oracle is a function from the points `X` to the values `Y`, a finite abelian group that the paper calls Σ. Messages
lie in `M` and keys in `K`. Computation is free for everybody, and only queries are counted.
-/

noncomputable section
namespace OneQuantumParty
open Matrix Shared.Quantum Cryptography
open scoped Kronecker

/-! ## Breaking a protocol -/

/-- A property of the transcript, Alice's key and Bob's key. -/
abbrev Event (M K : Type) := List M → K → K → Prop

inductive Party | alice | bob

/-- The key of this party, if Alice's is `a` and Bob's is `b`. -/
def Party.key {K : Type} : Party → K → K → K
  | alice, a, _ => a
  | bob, _, b => b

section
-- `prob H E` is the probability of the event `E` when some protocol is run with the oracle `H`.
variable {X Y M K : Type} [Finite X] [Finite Y] [Nonempty Y] (prob : (X → Y) → Event M K → ℝ)

/-- The probability that the keys agree, with a random oracle. The paper calls it `c`. -/
def agreement : ℝ := (randomOracle X Y).ex fun H => prob H fun _ a b => a = b

/-- The probability that Eve outputs the key of `party`. She receives the transcript and makes classical queries. -/
def success (eve : List M → QueryAlg X Y K) (party : Party) : ℝ :=
  (randomOracle X Y).ex fun H => prob H fun t a b => (eve t).run H = party.key a b

/-- For the key of either party, the protocol is broken with loss `δ` by an Eve who never makes more than `T`
queries. -/
def Broken (T δ : ℝ) : Prop :=
  ∀ party, ∃ eve : List M → QueryAlg X Y K, (∀ t, (eve t).AtMost ⌊T⌋₊) ∧ agreement prob - δ ≤ success prob eve party

end

/-! ## Protocols -/

/-- The steps of a protocol, in which Alice has the quantum register `A` and Bob has a classical memory with values in
`B`. The steps branch only on messages. So the transcript determines who acts next, and when each party queries. -/
inductive Steps (X Y A B M K : Type) [Fintype A] [DecidableEq A] [Fintype M] [Fintype K]
  /-- Alice applies a quantum channel to her memory. -/
  | aliceComputes (Φ : Op A → Op A) (valid : IsChannel Φ) (next : Steps X Y A B M K)
  /-- Alice makes a measurement and sends its outcome. -/
  | aliceSends (Φ : M → Op A → Op A) (valid : IsInstrument Φ) (next : M → Steps X Y A B M K)
  /-- Alice queries the oracle in superposition. -/
  | aliceQueries (next : Steps X Y A B M K)
  /-- Bob changes his memory, and may toss coins to do so. -/
  | bobComputes (step : B → Law B) (next : Steps X Y A B M K)
  /-- Bob sends a message. -/
  | bobSends (message : B → M) (next : M → Steps X Y A B M K)
  /-- Bob queries one point and stores what he likes of the answer, which may be nothing. -/
  | bobQueries (point : B → X) (store : B → Y → B) (next : Steps X Y A B M K)
  /-- Alice measures her key, and Bob computes his. -/
  | finish (aliceKey : K → Op A) (valid : IsPOVM aliceKey) (bobKey : B → K)

/-- Whatever the messages are, the two parties together make at most `n` queries. Messages are not counted. -/
def Steps.AtMost {X Y A B M K : Type} [Fintype A] [DecidableEq A] [Fintype M] [Fintype K] :
    Steps X Y A B M K → ℕ → Prop
  | .aliceComputes _ _ next, n | .bobComputes _ next, n => next.AtMost n
  | .aliceSends _ _ next, n | .bobSends _ next, n => ∀ m, (next m).AtMost n
  | .aliceQueries next, n | .bobQueries _ _ next, n => 1 ≤ n ∧ next.AtMost (n - 1)
  | .finish .., _ => True

/-- The memory of a quantum party consists of a point, a value and a workspace `W`. -/
abbrev Memory (X Y W : Type) := (X × Y) × W

variable {X Y W B M K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype W] [DecidableEq W] [Fintype M] [Fintype K]

/-- A quantum query applies the unitary |x, y, w⟩ ↦ |x, y + H x, w⟩. -/
def quantumQuery (H : X → Y) (ρ : Op (Memory X Y W)) : Op (Memory X Y W) :=
  standardOracle H ⊗ₖ (1 : Op W) * ρ * (standardOracle H ⊗ₖ (1 : Op W))ᴴ

open Classical in
/-- The probability of an event, when the steps are run with the oracle `H` from Alice's state `ρ` and Bob's memory `b`.
Her state is not normalized after a measurement, so its trace carries the probability of the outcome. -/
def Steps.prob (H : X → Y) : Steps X Y (Memory X Y W) B M K → Op (Memory X Y W) → B → Event M K → ℝ
  | .aliceComputes Φ _ next, ρ, b, E => next.prob H (Φ ρ) b E
  | .aliceSends Φ _ next, ρ, b, E => ∑ m, (next m).prob H (Φ m ρ) b fun t => E (m :: t)
  | .aliceQueries next, ρ, b, E => next.prob H (quantumQuery H ρ) b E
  | .bobComputes step next, ρ, b, E => (step b).ex fun b' => next.prob H ρ b' E
  | .bobSends message next, ρ, b, E => (next (message b)).prob H ρ b fun t => E (message b :: t)
  | .bobQueries point store next, ρ, b, E => next.prob H ρ (store b (H (point b))) E
  | .finish aliceKey _ bobKey, ρ, b, E => ∑ a, if E [] a (bobKey b) then expectation (aliceKey a) ρ else 0

variable (X Y M K) in
/-- A protocol. The parties' initial states are independent of each other and of the oracle. -/
structure Protocol : Type 1 where
  AliceWork : Type
  [fintype : Fintype AliceWork]
  [decidableEq : DecidableEq AliceWork]
  BobMemory : Type
  aliceStart : Op (Memory X Y AliceWork)
  aliceStart_isDensity : IsDensity aliceStart
  bobStart : BobMemory
  steps : Steps X Y (Memory X Y AliceWork) BobMemory M K

attribute [instance] Protocol.fintype Protocol.decidableEq

/-- The probability of an event when the protocol is run with the oracle `H`. -/
def Protocol.prob (P : Protocol X Y M K) (H : X → Y) : Event M K → ℝ := P.steps.prob H P.aliceStart P.bobStart

end OneQuantumParty
