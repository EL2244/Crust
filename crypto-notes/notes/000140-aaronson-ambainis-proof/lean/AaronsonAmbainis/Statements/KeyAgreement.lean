import AaronsonAmbainis.Definitions.Protocols

/-!
# Quantum key agreement that never errs

Section 10 of the paper. The eavesdropper is a decision tree for each transcript, so her queries are classical and
deterministic, and her running time is not counted. Nothing here depends on the distribution of the oracle.
-/

noncomputable section
namespace AaronsonAmbainis
open Shared.Quantum
open scoped Real

section
variable {Ω : ProductSpace} {O : QuantumAccess Ω} {Key : Type}

/-- For every oracle, the parties output two different keys with probability zero. Either may abort, by the output
`none`. -/
def Protocol.KeysNeverDiffer (P : Protocol O (Option Key) (Option Key)) : Prop :=
  ∀ H t k j, k ≠ j → P.prob H t (some k) (some j) = 0

/-- `eve` outputs the key, for every oracle and in every execution of positive probability in which neither party aborts. -/
def Protocol.KeyIsFoundBy (P : Protocol O (Option Key) (Option Key)) (eve : List P.Message → QueryTree Ω Key) : Prop :=
  ∀ H t k j, 0 < P.prob H t (some k) (some j) → (eve t).eval H = k

end

/-- **Theorem 10.1(a).** If the keys never differ, an eavesdropper finds the key with cubically many queries. -/
def CubicEavesdropper : Prop :=
  ∀ (Ω : ProductSpace) (O : QuantumAccess Ω) (Key : Type) [Fintype Key] [Nonempty Key]
    (P : Protocol O (Option Key) (Option Key)) (qA qB : ℕ),
    1 ≤ qA → 1 ≤ qB → P.QueriesAtMost qA qB → P.KeysNeverDiffer →
    ∃ eve, P.KeyIsFoundBy eve ∧ ∀ t H,
      (eve t).queries H ≤ π ^ 2 / 2 * min (qA ^ 2 * qB : ℝ) (qA * qB ^ 2) ∧
      (eve t).queries H < (0.62 : ℝ) * (qA + qB) ^ 3

/-- **Theorem 10.1(b).** With fewer than `π² qA² qB` queries she needs fewer than `2 qB` rounds, however many queries Alice
makes. -/
def EavesdropperInFewRounds : Prop :=
  ∀ (Ω : ProductSpace) (O : QuantumAccess Ω) (Key : Type) [Fintype Key] [Nonempty Key]
    (P : Protocol O (Option Key) (Option Key)) (qA qB : ℕ),
    1 ≤ qA → 1 ≤ qB → P.QueriesAtMost qA qB → P.KeysNeverDiffer →
    ∃ eve, P.KeyIsFoundBy eve ∧ ∀ t H, (eve t).queries H < π ^ 2 * qA ^ 2 * qB ∧ (eve t).rounds H < 2 * qB

/-- **Theorem 10.1(c).** If Alice's queries are classical, `qA qB` queries in `qB` rounds suffice. -/
def EavesdropperForClassicalAlice : Prop :=
  ∀ (Ω : ProductSpace) (O : QuantumAccess Ω) (Key : Type) [Fintype Key] [Nonempty Key]
    (P : Protocol O (Option Key) (Option Key)) (qA qB : ℕ),
    P.conversation.AliceQueriesClassically → P.QueriesAtMost qA qB → P.KeysNeverDiffer →
    ∃ eve, P.KeyIsFoundBy eve ∧ ∀ t H, (eve t).queries H ≤ qA * qB ∧ (eve t).rounds H ≤ qB

/-- **Theorem 10.3.** Let the last message be quantum, and let the parties always agree. From the transcript and
`4 π² min(qA² qB, qA qB²)` classical queries, the attacker computes a quantum instrument. She applies it to the last message,
which gives her an outcome `k` and a state to pass on to Alice. With probability one, both parties then output `k`, and each
key is as likely as it was without her. If Alice's measurement can abort, count that outcome as one more key. -/
def QuantumLastMessage : Prop :=
  ∀ (Ω : ProductSpace) (O : QuantumAccess Ω) (Key : Type) [Fintype Key] [DecidableEq Key] [Nonempty Key]
    (P : Protocol O Unit Unit) (M : LastMessage P Key) (qA qB : ℕ),
    M.QueriesAtMost qA qB → (∀ H t a b, a ≠ b → M.prob id H t a b = 0) →
    ∃ eve : List P.Message → QueryTree Ω (Key → Op M.Register → Op M.Register), ∀ t H,
      (eve t).queries H ≤ 4 * π ^ 2 * min (qA ^ 2 * qB : ℝ) (qA * qB ^ 2) ∧
      IsInstrument ((eve t).eval H) ∧
      ∀ k a b, M.prob ((eve t).eval H k) H t a b = if a = k ∧ b = k then M.prob id H t k k else 0

end AaronsonAmbainis
