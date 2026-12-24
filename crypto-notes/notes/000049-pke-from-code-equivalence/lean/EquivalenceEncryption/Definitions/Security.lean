import Shared.Cryptography.Definitions.Encryption
import Shared.LinearAlgebra.Definitions.Growth
import Shared.Quantum.Definitions.Efficient

/-! # Correctness, IND-CPA security, and the four meanings of "efficient"

These are the usual notions, for any scheme. `Samplable` and `PPT` are the library's probabilistic polynomial time on Turing
machines, `Efficient` is its deterministic polynomial time, and `QSamplable` is its quantum polynomial time. -/

noncomputable section
namespace EquivalenceEncryption
open Matrix Complexity Cryptography Shared Shared.Quantum Filter

/-! ## The IND-CPA experiment -/

/-- Two messages of equal length. -/
abbrev Messages : Type := {m : List Bool × List Bool // m.1.length = m.2.length}

/-- What an attacker does once it has the public key. It chooses two messages, and is left in some state, classical or quantum.
The state is described by how the attacker would go on to guess, for each challenge ciphertext. -/
abbrev Strategy (C : Type) : Type := Law (Messages × (C → Law Bool))

/-- Whether the attacker guesses which of its two messages was encrypted. -/
def wins {C : Type} (S : Strategy C) (enc : List Bool → Law C) : Law Bool :=
  S.bind fun (m, guess) => (unif Bool).bind fun b =>
    (enc (if b then m.val.2 else m.val.1)).bind fun c => (guess c).map fun g => decide (g = b)

/-- The advantage `|2 Pr[the guess is correct] - 1|` of the attacker `A`, for a random key. -/
def cpaAdvantage {PK SK C : Type} (gen : Law (PK × SK)) (enc : PK → List Bool → Law C) (A : PK → Strategy C) : ℝ :=
  |2 * (gen.bind fun key => wins (A key.1) (enc key.1)).pr (· = true) - 1|

/-! ## Attackers that run in polynomial time

The input `a` will consist of the security parameter, the advice and the public key. -/

section Attackers
variable {α : Type} [Coded α] {C Y : α → Type} [∀ a, Coded (C a)] [∀ a, Coded (Y a)]

/-- A classical attacker is two probabilistic polynomial-time machines. The first passes a string to the second. -/
def IsClassicalAttacker (S : ∀ a, Strategy (C a)) : Prop :=
  ∃ (choose : α → Law (Messages × List Bool)) (guess : ∀ a, List Bool × C a → Law Bool), Samplable choose ∧ PPT guess ∧
    ∀ a, S a = (choose a).map fun (m, state) => (m, fun c => guess a (state, c))

/-- A quantum circuit, written as a list of standard gates (NOT, CNOT, Toffoli, Hadamard, powers of T) with their qubits. -/
abbrev GateList : Type := List (ℕ × List ℕ)

/-- A quantum attacker runs a circuit on |0…0⟩, measures some qubits and computes the messages from the outcome. **The other
qubits are kept in superposition while it waits for the challenge.** From the outcome and the challenge it computes a second
circuit. It runs that circuit, measures every qubit, and computes its guess from all that it has seen. The qubits are counted
before the challenge arrives, which is enough because an efficient scheme has challenges of polynomial length. -/
structure QuantumAttacker (α : Type) (C : α → Type) : Type where
  (kept measured : α → ℕ)
  first : α → GateList
  messages : α → List Bool → Messages
  second : ∀ a, List Bool × C a → GateList
  guess : ∀ a, (List Bool × C a) × List Bool → Bool

/-- The probability that the messages and the guess lie in `E`, if the challenge is `c`. The sum is over the outcomes `u` of the
first measurement, and `ψ` is the state after it, left unnormalized. -/
def QuantumAttacker.prob (P : QuantumAttacker α C) (a : α) (c : C a) (E : Messages × Bool → Prop) : ℝ :=
  let run := codeOp numberedGate (P.kept a + P.measured a)
  ∑ u : Fin (P.measured a) → Bool,
    let ψ := proj (fun z => z ∘ Fin.natAdd (P.kept a) = u) *ᵥ (run (P.first a) *ᵥ zeros)
    outcomeProb (run (P.second a (.ofFn u, c)) *ᵥ ψ) fun z => E (P.messages a (.ofFn u), P.guess a ((.ofFn u, c), .ofFn z))

/-- Each of its classical parts is a polynomial-time machine. The numbers of qubits are written in unary. -/
structure QuantumAttacker.IsPolyTime (P : QuantumAttacker α C) : Prop where
  kept : PolyTime P.kept
  measured : PolyTime P.measured
  first : PolyTime P.first
  messages : Efficient P.messages
  second : Efficient P.second
  guess : Efficient P.guess

/-- `S` is what `P` does: for every challenge, they give the messages and the guess the same joint distribution. -/
def QuantumAttacker.Plays (P : QuantumAttacker α C) (S : ∀ a, Strategy (C a)) : Prop :=
  ∀ a c E, ((S a).bind fun (m, guess) => (guess c).map fun g => (m, g)).pr E = P.prob a c E

inductive Computer : Type
  | classical
  | quantum

/-- On the input `a`, this kind of computer can produce an output with the distribution `μ a` in polynomial time. -/
def Computer.Samples : Computer → (∀ a, Law (Y a)) → Prop
  | .classical, μ => Samplable μ
  | .quantum, μ => QSamplable μ

/-- On the input `a`, this kind of computer can carry out the strategy `S a` in polynomial time. -/
def Computer.Plays : Computer → (∀ a, Strategy (C a)) → Prop
  | .classical, S => IsClassicalAttacker S
  | .quantum, S => ∃ P : QuantumAttacker α C, P.IsPolyTime ∧ P.Plays S

/-- A classical machine draws from `μ a` to within statistical distance `2⁻ʲ`, in time polynomial in `j` and the length of `a`. -/
def NearlySamplable (μ : ∀ a, Law (Y a)) : Prop :=
  ∃ ρ : ∀ a, ℕ → Law (Y a), PPT ρ ∧ ∀ a j, Close (1 / 2 ^ j) (ρ a j) (μ a)

/-- The same for an algorithm with a parameter and an input. -/
def NearlyPPT (f : ∀ a, C a → Law (Y a)) : Prop := NearlySamplable fun x : Σ a, C a => f x.1 x.2

end Attackers

/-! ## The four meanings of "efficient" -/

/-- Probabilistic or quantum polynomial time, with or without classical advice. -/
structure Model : Type where
  computer : Computer
  advised : Bool

/-- The advice is one string for each security parameter. It has polynomial length, or is empty. -/
def Model.Allows (𝓜 : Model) (advice : ℕ → List Bool) : Prop :=
  if 𝓜.advised then PolyBounded fun k => (advice k).length else ∀ k, advice k = []

variable {X Y PK SK C : ℕ → Type} [∀ k, Coded (X k)] [∀ k, Coded (Y k)] [∀ k, Coded (PK k)] [∀ k, Coded (C k)]

/-- The randomized algorithm `A` is efficient. The machine is given `k` in unary, the advice and the input. -/
def Model.HasAlgorithm (𝓜 : Model) (A : ∀ k, X k → Law (Y k)) : Prop :=
  ∃ (advice : ℕ → List Bool) (machine : ∀ a : Σ k, List Bool × X k, Law (Y a.1)),
    𝓜.Allows advice ∧ 𝓜.computer.Samples machine ∧ ∀ k x, A k x = machine ⟨k, advice k, x⟩

/-- The attacker `A` is efficient. -/
def Model.HasAttacker (𝓜 : Model) (A : ∀ k, PK k → Strategy (C k)) : Prop :=
  ∃ (advice : ℕ → List Bool) (machine : ∀ a : Σ k, List Bool × PK k, Strategy (C a.1)),
    𝓜.Allows advice ∧ 𝓜.computer.Plays machine ∧ ∀ k pk, A k pk = machine ⟨k, advice k, pk⟩

/-! ## Correct and secure schemes

The schemes are numbered by `k`. The paper's security parameter, the length of the codes, is `n = 4 k`. -/

/-- Messages of any polynomial length are decrypted wrongly with probability at most `2⁻ⁿ`, for all large `n`. The message may
depend on the keys. -/
def Correct (E : ∀ k, Encryption (PK k) (SK k) (List Bool) (C k)) : Prop :=
  ∀ c : ℕ, ∀ᶠ k in atTop, ∀ m : PK k × SK k → List Bool, (∀ key, (m key).length ≤ k ^ c) →
    ((E k).gen.ex fun key => (E k).error key (m key)) ≤ 1 / 2 ^ (4 * k)

/-- **IND-CPA security:** every efficient attacker has negligible advantage. -/
def Secure (𝓜 : Model) (E : ∀ k, Encryption (PK k) (SK k) (List Bool) (C k)) : Prop :=
  ∀ A : ∀ k, PK k → Strategy (C k), 𝓜.HasAttacker A → Negligible fun k => cpaAdvantage (E k).gen (E k).enc (A k)

end EquivalenceEncryption
