import NoQuantumKEM.Definitions.Encryption
import Shared.Cryptography.Definitions.Levels

/-!
# Black-box constructions

Definition 11.1 of the paper, and its variant for reductions that rewind the adversary. A reduction, like a scheme, may
compute without limit between its queries.
-/

noncomputable section
namespace NoQuantumKEM
open Filter Matrix Shared Shared.Quantum
open Cryptography (Negligible)

/-! ## Oracle access to a function on all strings -/

/-- Strings of `ℓ` bits. Their sum is XOR. -/
abbrev BitString (ℓ : ℕ) : Type := Fin ℓ → ZMod 2

/-- A length-preserving function on strings. -/
abbrev LengthPreserving : Type := ∀ ℓ, BitString ℓ → BitString ℓ

def IsPermutation (F : LengthPreserving) : Prop := ∀ ℓ, (F ℓ).Bijective

/-- The law of a function that acts on the strings of each length as an independent uniform permutation. -/
def randomPermutation : MeasureTheory.Measure LengthPreserving :=
  .infinitePi fun _ => ProbabilityTheory.uniformOn {π | π.Bijective}

/-- A query register for the lengths up to `L`. The length of a query can be in superposition too. -/
abbrev QueryUpTo (L : ℕ) : Type := Σ ℓ : Fin (L + 1), BitString ℓ × BitString ℓ

/-- A quantum query to `F`. -/
def oracleOf (F : LengthPreserving) {L : ℕ} : Op (QueryUpTo L) := basisMap fun ⟨ℓ, x, y⟩ => ⟨ℓ, x, y + F ℓ x⟩

/-- The probability that the algorithm `I`, with the oracle `O`, finds a preimage of `F x` for a uniform `x`. -/
def findsPreimage {Q : Type} [Fintype Q] [DecidableEq Q] {κ : ℕ} (I : QueryChannel Q (BitString κ) (BitString κ))
    (O : Op Q) (F : LengthPreserving) : ℝ :=
  (unif (BitString κ)).ex fun x => I.prob O (ketbra (ket (F κ x)) (ket (F κ x))) (F κ · = F κ x)

/-! ## Constructions -/

variable (allowed : LengthPreserving → Prop) {L : ℕ → ℕ} (scheme : ∀ κ, Encryption (QueryUpTo (L κ)))

/-- The scheme is efficient. With each allowed function, a uniform bit is decrypted correctly with probability
`1/2 + 1/poly`, for one polynomial, from some `κ` on that may depend on the function. Definition 11.1 asks for 2/3, and
the remark after it for this advantage on each plaintext, so we ask for less. -/
structure IsConstruction : Prop where
  efficient : Efficient scheme
  correct : ∃ c : ℕ, ∀ F, allowed F → ∀ᶠ κ : ℕ in atTop, 1 / 2 + 1 / (κ : ℝ) ^ c ≤ (scheme κ).correctness (oracleOf F)

/-- For infinitely many `κ`, the adversary `A` has the advantage `1 / κ ^ c` against the scheme with the oracle `F`. -/
def Breaks (F : LengthPreserving) (c : ℕ) (A : ∀ κ, Op (scheme κ).Challenge → Op Bool) : Prop :=
  ∃ᶠ κ : ℕ in atTop, 1 / 2 + 1 / (κ : ℝ) ^ c ≤ (scheme κ).guessProb (oracleOf F) (A κ)

/-! ## Reductions that call the adversary as a channel -/

/-- A security parameter up to `N`, together with a register for that parameter. -/
abbrev ParameterUpTo (N : ℕ) (Space : ℕ → Register) : Type := Σ κ : Fin (N + 1), Space κ

/-- An algorithm that tries to invert `F` on strings of length `κ`, with oracle access to `F` and to an adversary. Each
round takes the adversary's last answer and the quantum memory, queries `F`, and ends with a call to the adversary. It
chooses the security parameter of that call and a challenge, which may be entangled with the memory. -/
structure Reduction (Challenge : ℕ → Register) (κ : ℕ) : Type 1 where
  /-- A bound on the lengths of its queries to `F`. -/
  longestQuery : ℕ
  /-- A bound on the security parameters with which it calls the adversary. -/
  largestParameter : ℕ
  Memory : Register
  /-- The first contents of the memory, given the string to be inverted. -/
  start : BitString κ → Memory
  rounds :
    List (QueryChannel (QueryUpTo longestQuery) (Bool × Memory) (ParameterUpTo largestParameter Challenge × Memory))
  finish : QueryChannel (QueryUpTo longestQuery) (Bool × Memory) (BitString κ)

section
variable {Challenge : ℕ → Register} {κ : ℕ}

/-- A call to the adversary `A` measures the security parameter, and applies the channel for that parameter. -/
def callAdversary (A : ∀ κ, Op (Challenge κ) → Op Bool) {N : ℕ} (ρ : Op (Σ κ : Fin N, Challenge κ)) : Op Bool :=
  ∑ κ : Fin N, A κ (blockDiag' ρ κ)

/-- The number of queries to `F` and of calls to the adversary, plus the length of the largest parameter in unary. -/
def Reduction.cost (R : Reduction Challenge κ) : ℕ :=
  (R.rounds.map fun round => round.queries + 1).sum + R.finish.queries + R.largestParameter

/-- The probability that `R`, with the adversary `A`, finds a preimage of `F x` for a uniform `x`. -/
def Reduction.inversionProb (R : Reduction Challenge κ) (F : LengthPreserving)
    (A : ∀ κ, Op (Challenge κ) → Op Bool) : ℝ :=
  (unif (BitString κ)).ex fun x =>
    let first := ket (false, R.start (F κ x))
    let last := R.rounds.foldl (fun ρ round => onLeft (callAdversary A) (round.run (oracleOf F) ρ)) (ketbra first first)
    R.finish.prob (oracleOf F) last (F κ · = F κ x)

end

/-- For each inverse polynomial there is a reduction. Given any family of channels that has this advantage, it inverts
`F` with non-negligible probability. -/
def HasReduction : Prop :=
  ∀ c, ∃ R : ∀ κ, Reduction (fun κ' => (scheme κ').Challenge) κ, PolyBounded (fun κ => (R κ).cost) ∧
    ∀ F A, allowed F → (∀ κ, IsChannel (A κ)) → Breaks scheme F c A → ¬Negligible fun κ => (R κ).inversionProb F A

/-- **Definition 11.1.** A quantum fully black-box construction of public-key encryption, from one-way functions of the
allowed kind. -/
structure IsBlackBoxConstruction : Prop extends IsConstruction allowed scheme where
  secure : HasReduction allowed scheme

/-! ## Reductions that rewind the adversary

Now the adversary is any unitary on an answer bit, a challenge and a workspace of qubits. These are the paper's circuits
of any size, since with CNOT and arbitrary one-qubit gates every unitary on qubits is a circuit. The reduction holds the
three registers, and can apply the unitary and its inverse. -/

/-- A register of `w` qubits. -/
abbrev Qubits (w : ℕ) : Register := ⟨Fin w → Bool⟩

/-- Apply `U` to the challenge and a blank workspace, and keep the answer. -/
def channelOf {Challenge Work : Register} (U : Op (Bool × Challenge × Work)) (blank : Work) (ρ : Op Challenge) :
    Op Bool :=
  let V := U * basisMap fun challenge : Challenge => (false, challenge, blank)
  traceRight (V * ρ * Vᴴ)

/-- The operators `U κ` for `κ < N`, as one block-diagonal operator. -/
def directSum {Space : ℕ → Register} (U : ∀ κ, Op (Space κ)) {N : ℕ} : Op (Σ κ : Fin N, Space κ) :=
  blockDiagonal' fun κ => U κ

/-- An algorithm that tries to invert `F` on strings of length `κ`. Each of its queries goes to `F`, to the adversary's
unitary for some security parameter, or to the inverse of that unitary. All these choices can be in superposition. -/
structure RewindingReduction (Space : ℕ → Register) (κ : ℕ) : Type 1 where
  /-- A bound on the lengths of its queries to `F`. -/
  longestQuery : ℕ
  /-- A bound on the security parameters with which it calls the adversary. -/
  largestParameter : ℕ
  algorithm : QueryChannel
    (QueryUpTo longestQuery ⊕ ParameterUpTo largestParameter Space ⊕ ParameterUpTo largestParameter Space)
    (BitString κ) (BitString κ)

/-- The number of queries of all kinds, plus the length of the largest parameter in unary. -/
def RewindingReduction.cost {Space : ℕ → Register} {κ : ℕ} (R : RewindingReduction Space κ) : ℕ :=
  R.algorithm.queries + R.largestParameter

/-- The probability that `R`, with the adversary `U`, finds a preimage of `F x` for a uniform `x`. -/
def RewindingReduction.inversionProb {Space : ℕ → Register} {κ : ℕ} (R : RewindingReduction Space κ)
    (F : LengthPreserving) (U : ∀ κ, Op (Space κ)) : ℝ :=
  findsPreimage R.algorithm (either (oracleOf F) (either (directSum U) (directSum U)ᴴ)) F

/-- `HasReduction` for such adversaries. The workspace starts with all qubits 0, and the reduction may depend on its
width. -/
def HasRewindingReduction : Prop :=
  ∀ c (width : ℕ → ℕ),
    ∃ R : ∀ κ, RewindingReduction (fun κ' => ⟨Bool × (scheme κ').Challenge × Qubits (width κ')⟩) κ,
      PolyBounded (fun κ => (R κ).cost) ∧
      ∀ F (U : ∀ κ, Op (Bool × (scheme κ).Challenge × Qubits (width κ))), allowed F → (∀ κ, IsUnitary (U κ)) →
        Breaks scheme F c (fun κ => channelOf (U κ) fun _ => false) → ¬Negligible fun κ => (R κ).inversionProb F U

/-- Definition 11.1 for such adversaries, as in the last sentence of Section 11. -/
structure IsRewindingConstruction : Prop extends IsConstruction allowed scheme where
  secure : HasRewindingReduction allowed scheme

end NoQuantumKEM
