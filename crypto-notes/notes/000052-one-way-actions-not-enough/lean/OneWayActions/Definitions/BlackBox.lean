import OneWayActions.Definitions.KeyAgreement
import Shared.Cryptography.Definitions.ZeroKnowledge

/-!
# Fully black-box constructions

The notion is that of Reingold, Trevisan and Vadhan. The scheme uses the assumed primitive only as a black box, and its
proof of security uses the eavesdropper only as a black box. Neither the primitive nor the eavesdropper need be efficient.

This file is needed only for the statement `NoBlackBoxConstruction`.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Filter Classical

variable {α : Type} [Coded α]

/-! ## Black boxes -/

/-- The black box of a family of functions. It says whether bit `j` of the code of `f a x` is `b`, and nothing else. -/
def boxOf {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] (f : ∀ a, X a → Y a) : Oracle := fun question =>
  ∃ (input : Σ a, X a) (j : ℕ) (b : Bool), question = encode (input, j, b) ∧ (encode (f input.1 input.2))[j]? = some b

/-- Several oracles in one. A question begins by saying which of them is meant. -/
def Oracle.join : List Oracle → Oracle
  | first :: _, false :: question => first question
  | _ :: others, true :: question => join others question
  | _, _ => false

/-- Any function from strings to bits is an eavesdropper. It is applied to what she sees, followed by her coins. -/
def Oracle.guess (E : Oracle) (coins : α → ℕ) (view : α) : Law F2 :=
  law fun r : Str (coins view) => if E (encode (view, r)) then 1 else 0

/-- **What a fully black-box construction does for one implementation of a primitive.** The implementation consists of the
`boxes`, and `Hard O n S` says that at the parameter `n` it meets the assumption, with hardness `S` for circuits with the
oracle `O`.

Machines with the boxes run a key agreement protocol or an encryption scheme. It withstands every eavesdropper `E`, however
powerful, unless circuits that call `E` and the boxes break the primitive. We are going to rule this out, so we are
generous. The scheme may depend on the implementation. The circuits may depend on everything, and may have any subexponential
size. And for an insecure implementation nothing is asked, not even correctness. -/
def GivesPublicKeys (boxes : List Oracle) (Hard : Oracle → ℕ → ℝ → Prop) : Prop :=
  let harmless : Eavesdroppers := fun eve => ∃ (E : Oracle) (coins : _), PolyTime coins ∧ eve = E.guess coins ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, Hard (.join (E :: boxes)) n (2 ^ (c * n))
  (Oracle.join boxes).HasKeyAgreementAgainst harmless ∨ (Oracle.join boxes).HasEncryptionAgainst harmless

/-! ## Algorithms that need not be efficient -/

/-- A function of an input and of polynomially many fair coins. -/
structure Randomized (Y : α → Type) where
  coins : α → ℕ
  few : PolyTime coins
  run : ∀ a, Str (coins a) → Y a

/-- A sampler for the laws `μ n`. As in `Oracle.Samples`, it is told a precision `k`. -/
structure Sampler {Y : ℕ → Type} (μ : ∀ n, Law (Y n)) extends Randomized fun p : ℕ × ℕ => Y p.1 where
  close : ∀ n k, Close (1 / 2 ^ k) (law (run (n, k))) (μ n) ∧ (law (run (n, k))).support ⊆ (μ n).support

/-- A statistical zero-knowledge proof for `L`. As is usual for SZK, the simulator is for the honest verifier. (It might
output a conversation that is too long, but a construction can discard that unread.) -/
structure ProofSystem (L : Set α) where
  V : α → Verifier
  P : ∀ x, (V x).Prover
  simulator : Randomized fun x => (V x).View
  sizes : PolyTime fun x => ((V x).coins, (V x).rounds, (V x).questionLength, (V x).answerLength)
  complete : ∀ x ∈ L, 2 / 3 ≤ (V x).acceptance (P x)
  sound : ∀ x ∉ L, ∀ cheat, (V x).acceptance cheat ≤ 1 / 3
  zeroKnowledge : ∃ ε, Negligible ε ∧ ∀ x ∈ L, statDist (law (simulator.run x)) ((V x).view (P x)) ≤ ε (codeLength x)

/-- Its algorithms, other than the all-powerful prover. -/
def ProofSystem.boxes {L : Set α} (Z : ProofSystem L) : List Oracle :=
  [boxOf fun x => (Z.V x).ask, boxOf fun x => (Z.V x).accepts, boxOf Z.simulator.run]

end OneWayActions
