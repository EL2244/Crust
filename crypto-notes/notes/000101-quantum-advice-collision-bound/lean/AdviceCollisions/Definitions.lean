import Shared.Quantum.Definitions.Queries
import Shared.Cryptography.Definitions.Queries
import Shared.Probability.Definitions

/-!
# Salted Merkle–Damgård hashing, and adversaries with advice

These are the definitions of Section 4, with the classical adversaries of Section 1 beside them. `V` is the set of chaining values,
and the compression function is `H : V × Block → V`. An adversary may study `H` without limit and keep advice of size `S`. It is
then given a random salt, and has `T` queries in which to find a collision. Its time and its working memory are not limited.
-/

noncomputable section
namespace AdviceCollisions
open Shared.Quantum Cryptography
variable {V Block : Type} {S T : ℕ}

/-! ## Collisions -/

/-- The Merkle–Damgård hash. The salt is the first chaining value, and each block `m` replaces the value `v` by `H (v, m)`. -/
def MD (H : V × Block → V) (salt : V) (message : List Block) : V := message.foldl (fun v m => H (v, m)) salt

/-- A `B`-block collision: two different messages, each of between `1` and `B` blocks, with the same hash. There is no padding.
A collision under an injective padding rule is a collision of the padded messages, so the upper bounds cover it too. -/
structure IsCollision (B : ℕ) (H : V × Block → V) (salt : V) (messages : List Block × List Block) : Prop where
  different : messages.1 ≠ messages.2
  first_length : 1 ≤ messages.1.length ∧ messages.1.length ≤ B
  second_length : 1 ≤ messages.2.length ∧ messages.2.length ≤ B
  same_hash : MD H salt messages.1 = MD H salt messages.2

/-! ## Classical adversaries -/

variable (V Block) in
/-- An adversary with `S` bits of advice and `T` classical queries. It has no coins, since the best ones can be built in. -/
structure ClassicalAdversary (S T : ℕ) where
  advice : (V × Block → V) → Fin S → Bool
  algorithm (advice : Fin S → Bool) (salt : V) : QueryAlg (V × Block) V (List Block × List Block)
  queries_le : ∀ advice salt, (algorithm advice salt).AtMost T

variable [Fintype V] [Fintype Block]

/-- The probability of finding a `B`-block collision, for a uniform compression function and a uniform salt. -/
def ClassicalAdversary.success [Nonempty V] (A : ClassicalAdversary V Block S T) (B : ℕ) : ℝ :=
  (unif (V × Block → V)).ex fun H => (unif V).pr fun salt => IsCollision B H salt ((A.algorithm (A.advice H) salt).run H)

/-! ## Quantum adversaries

A quantum query maps `|v, m⟩ |z⟩` to `|v, m⟩ |z + H (v, m)⟩`, so the chaining values must form a group. -/

variable [DecidableEq V] [DecidableEq Block]

variable (V Block) in
/-- An adversary with `S` qubits of advice and `T` quantum queries (Definition 4.1). -/
structure Adversary (S T : ℕ) where
  /-- The advice is any mixed state of `S` qubits. It is the only part that may depend on the compression function. -/
  advice : (V × Block → V) → Op (Fin S → Bool)
  advice_isDensity : ∀ H, IsDensity (advice H)
  /-- The register that is measured at the end. -/
  Output : Type
  [outputFintype : Fintype Output] [outputDecEq : DecidableEq Output]
  /-- Given the salt, the algorithm puts the advice in a workspace of any size, and alternates between queries and unitaries. -/
  algorithm (salt : V) : QueryChannel ((V × Block) × V) (Fin S → Bool) Output
  queries_le : ∀ salt, (algorithm salt).queries ≤ T
  /-- The two messages that an outcome of the measurement stands for. -/
  messages : Output → List Block × List Block

attribute [instance] Adversary.outputFintype Adversary.outputDecEq

/-- The probability of finding a `B`-block collision, for a uniform compression function and a uniform salt. -/
def Adversary.success [AddCommGroup V] (A : Adversary V Block S T) (B : ℕ) : ℝ :=
  (unif (V × Block → V)).ex fun H => (unif V).ex fun salt =>
    (A.algorithm salt).prob (standardOracle H) (A.advice H) fun outcome => IsCollision B H salt (A.messages outcome)

/-- The advice is always a string of bits. -/
def Adversary.HasClassicalAdvice (A : Adversary V Block S T) : Prop :=
  ∀ H, ∃ bits : Fin S → Bool, A.advice H = ketbra (ket bits) (ket bits)

end AdviceCollisions
