import Shared.Cryptography.Definitions.OracleProtocols

/-!
# The model

This is the model of Section 1 of the paper. Most of it comes from the shared library.

* A `Law` is a distribution with finite support, with expectation `ex` and probability `pr`. The law of `f ω` for a
  uniform `ω` is `law f`.
* An oracle is a function `Q → R` that is drawn from a law `world`. The random oracle that answers each point `x`
  independently from the law `answer x` is the product `Law.pi answer`.
* A `QueryAlg` is a decision tree, so its computation is free and only its queries count.
* In an `OracleProtocol Q R A B M K`, Alice and Bob draw independent coins in `A` and `B`, send messages in `M` in turn,
  and output secrets in `K`. They may query the oracle adaptively before each message and before their outputs. The
  library calls the laws of their coins `secretA` and `secretB`, and the algorithms for their outputs `keyA` and `keyB`.
* `P.Budget world QA QB` says that they ask at most `QA` and `QB` queries in every session. A repeated query is free for
  them, so a party can remember everything, by running its earlier steps again.
* `P.error world` is the probability that their secrets differ.
-/

noncomputable section
namespace MerkleOptimal
open Cryptography

variable {Q R Q' R' A B M K α : Type}

/-! ## Oracles -/

/-- Two independent oracles side by side. -/
def together (μ : Law (Q → R)) (ν : Law (Q' → R')) : Law (Q ⊕ Q' → R ⊕ R') :=
  (μ.prod ν).map fun O => Sum.map O.1 O.2

section
variable {Key : Type} [Finite Key] (Block : Key → Type) [∀ κ, Finite (Block κ)]

/-- The ideal cipher. Each key `κ` has an independent uniform permutation of its own set of blocks. The query
`⟨κ, true, x⟩` encrypts `x`, and `⟨κ, false, y⟩` decrypts `y`. An answer repeats the key only so that all answers have
one type. -/
def cipher : Law ((Σ κ, Bool × Block κ) → Σ κ, Block κ) :=
  law fun (π : ∀ κ, Equiv.Perm (Block κ)) ⟨κ, q⟩ => ⟨κ, bothWays (π κ) q⟩

/-- The same permutations, when nobody can decrypt. -/
def forwardOnly : Law ((Σ κ, Block κ) → Σ κ, Block κ) :=
  law fun (π : ∀ κ, Equiv.Perm (Block κ)) ⟨κ, x⟩ => ⟨κ, π κ x⟩

end

/-! ## Breaking a protocol -/

/-- Eve's loss `Pr[s_A = s_B] - Pr[s_E = s_B]`, if her output is `eve t O` when the messages are `t` and the oracle is
`O`. Below, she reaches `O` only through queries. -/
def loss (P : OracleProtocol Q R A B M K) (world : Law (Q → R)) (eve : List M → (Q → R) → K) : ℝ :=
  (1 - P.error world) - world.ex fun O => P.secretA.ex fun a => P.secretB.pr fun b =>
    let t := (P.withOracle O).transcript a b
    eve t O = (P.keyB b t).run O

/-- Some eavesdropper, who sees the messages and never asks more than `queries` queries, has loss at most `γ`. -/
def Broken (P : OracleProtocol Q R A B M K) (world : Law (Q → R)) (γ queries : ℝ) : Prop :=
  ∃ eve : List M → QueryAlg Q R K,
    (∀ t, (eve t).AtMost ⌊queries⌋₊) ∧ loss P world (fun t O => (eve t).run O) ≤ γ

/-- Every protocol in which Alice asks at most `QA` queries and Bob at most `QB` is broken with loss `γ`. -/
def AllBroken (world : Law (Q → R)) (QA QB : ℕ) (γ queries : ℝ) : Prop :=
  ∀ (A B M K : Type) (P : OracleProtocol Q R A B M K), P.Budget world QA QB → Broken P world γ queries

/-- In some protocol with these bounds, the parties agree on a bit in two messages with probability at least 0.99, and
yet every eavesdropper with at most `queries` queries loses more than `γ`. -/
def SomeUnbroken (world : Law (Q → R)) (QA QB : ℕ) (γ queries : ℝ) : Prop :=
  ∃ (A B M : Type) (P : OracleProtocol Q R A B M Bool),
    P.Budget world QA QB ∧ P.messages = 2 ∧ P.error world ≤ 1 / 100 ∧ ¬Broken P world γ queries

/-! ## Asking in parallel -/

/-- An algorithm that works in batches. It asks a set of queries at once, and sees all their answers before it chooses
the next set. -/
inductive BatchAlg (Q R α : Type) : Type
  | ret (a : α)
  | ask (batch : Finset Q) (k : (batch → R) → BatchAlg Q R α)

/-- The output when the oracle is `O`. -/
def BatchAlg.run (O : Q → R) : BatchAlg Q R α → α
  | ret a => a
  | ask _ k => (k fun q => O q).run O

/-- The algorithm asks at most `b` batches, with at most `n` queries in all, whatever the answers are. -/
def BatchAlg.AtMost : BatchAlg Q R α → (b n : ℕ) → Prop
  | ret _, _, _ => True
  | ask _ _, 0, _ => False
  | ask batch k, b + 1, n => batch.card ≤ n ∧ ∀ answers, (k answers).AtMost b (n - batch.card)

/-- Every protocol in which Alice asks at most `QA` queries and Bob at most `QB` is broken with loss `γ` by an
eavesdropper who never asks more than `batches` batches, nor more than `queries` queries in all. -/
def AllBrokenInBatches (world : Law (Q → R)) (QA QB : ℕ) (γ batches queries : ℝ) : Prop :=
  ∀ (A B M K : Type) (P : OracleProtocol Q R A B M K), P.Budget world QA QB →
    ∃ eve : List M → BatchAlg Q R K,
      (∀ t, (eve t).AtMost ⌊batches⌋₊ ⌊queries⌋₊) ∧ loss P world (fun t O => (eve t).run O) ≤ γ

end MerkleOptimal
