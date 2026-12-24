import Shared.Quantum.Definitions.Queries
import Shared.Probability.Definitions

/-!
# Eavesdroppers with a small memory (Section 4.1)

The hash is a function `H : X → Y`. Keys are elements of `Y`, and `T` is the type of transcripts.
-/

noncomputable section
namespace SmallMemory
open Matrix Shared.Quantum
open scoped Kronecker

/-! ## Key agreement -/

/-- The result of one run of a protocol. -/
structure Outcome (T Y : Type) where
  transcript : T
  aliceKey : Y
  bobKey : Y

/-- A protocol as seen from outside: for each hash, the distribution of the outcome over the parties' private coins. -/
abbrev KeyAgreement (X Y T : Type) := (X → Y) → Law (Outcome T Y)

/-- The two keys are equal, whatever the hash and the coins. -/
def AlwaysAgrees {X Y T : Type} (P : KeyAgreement X Y T) : Prop := ∀ H, ∀ o ∈ (P H).support, o.aliceKey = o.bobKey

/-! ## Quantum eavesdroppers -/

/-- **Definition 4.1.** Eve has one quantum register, which consists of the input of a query, its answer and a workspace.
Before, between and after her queries she applies quantum channels to it. These may depend in any way on her view, which she
can therefore reread for free, and on her coins. At the end she measures the register. -/
structure Eavesdropper (X Y View Out : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] : Type 1 where
  Work : Type
  [fintype : Fintype Work]
  [decidableEq : DecidableEq Work]
  Coins : Type
  coins : Law Coins
  queries : ℕ
  /-- The basis state in which the register starts. -/
  start : (X × Y) × Work
  /-- What she does when she has made the given number of queries. -/
  channel : View → Coins → ℕ → Op ((X × Y) × Work) → Op ((X × Y) × Work)
  isChannel : ∀ view c q, IsChannel (channel view c q)
  /-- Her output, as a function of the result of the final measurement. -/
  output : (X × Y) × Work → Out

attribute [instance] Eavesdropper.fintype Eavesdropper.decidableEq

variable {X Y T View Out : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

namespace Eavesdropper

/-- The size of her register, in qubits. -/
def memory (E : Eavesdropper X Y View Out) : ℝ := Real.logb 2 (Fintype.card ((X × Y) × E.Work))

/-- The density matrix of her register after `q` queries `|x, y⟩ ↦ |x, y + H x⟩` and `q + 1` channels. -/
def state (E : Eavesdropper X Y View Out) (H : X → Y) (view : View) (c : E.Coins) : ℕ → Op ((X × Y) × E.Work)
  | 0 => E.channel view c 0 (ketbra (ket E.start) (ket E.start))
  | q + 1 =>
    let Q := standardOracle H ⊗ₖ (1 : Op E.Work)
    E.channel view c (q + 1) (Q * state E H view c q * Qᴴ)

/-- The probability that her output is `out`. -/
def prob (E : Eavesdropper X Y View Out) (H : X → Y) (view : View) (out : Out) : ℝ :=
  E.coins.ex fun c => expectation (proj fun r => E.output r = out) (E.state H view c E.queries)

/-- Her advantage in telling the key from a uniform string, when the hash is a uniformly random function. From the start, her
view is the transcript and a challenge, which is one of these two strings. -/
def advantage (E : Eavesdropper X Y (T × Y) Bool) (P : KeyAgreement X Y T) : ℝ :=
  |((unif (X → Y)).ex fun H => (P H).ex fun o => E.prob H (o.transcript, o.aliceKey) true) -
    (unif (X → Y)).ex fun H => (P H).ex fun o => (unif Y).ex fun u => E.prob H (o.transcript, u) true|

end Eavesdropper

/-- No eavesdropper with so many queries and so many qubits has an advantage above `δ`. -/
def Secure (P : KeyAgreement X Y T) (queries memory δ : ℝ) : Prop :=
  ∀ E : Eavesdropper X Y (T × Y) Bool, E.queries ≤ queries → E.memory ≤ memory → E.advantage P ≤ δ

/-! ## Classical eavesdroppers

These appear only in the attacks. They are a special case of the quantum ones (`ClassicalIsQuantum`). -/

/-- A deterministic classical eavesdropper. As above, her steps may depend in any way on her view and on the number of
queries that she has made, and all that she keeps of the answers is her state. -/
structure ClassicalEavesdropper (X Y View Out : Type) : Type 1 where
  State : Type
  [fintype : Fintype State]
  queries : ℕ
  start : State
  ask : View → ℕ → State → X
  update : View → ℕ → State → Y → State
  output : State → Out

attribute [instance] ClassicalEavesdropper.fintype

namespace ClassicalEavesdropper

/-- The number of bits in her state, one query and its answer. -/
def memory (E : ClassicalEavesdropper X Y View Out) : ℝ := Real.logb 2 (Fintype.card ((X × Y) × E.State))

/-- Her state after `q` queries. -/
def state (E : ClassicalEavesdropper X Y View Out) (H : X → Y) (view : View) : ℕ → E.State
  | 0 => E.start
  | q + 1 => let s := state E H view q; E.update view q s (H (E.ask view q s))

/-- Her output. -/
def run (E : ClassicalEavesdropper X Y View Out) (H : X → Y) (view : View) : Out := E.output (E.state H view E.queries)

end ClassicalEavesdropper
end SmallMemory
