import QuantumIdealCipher.Definitions.Efficiency

/-! # Ideal models, and what it means to build one from another

The notions of this file are asymptotic in a security parameter `n`. There are two senses in which a construction can
take the place of an ideal object. It may be indifferentiable from it, and it may preserve the security of every scheme
in every single-stage game. -/

noncomputable section
namespace QuantumIdealCipher
open Shared Shared.Quantum Complexity Cryptography

/-- An ideal object for each value of the security parameter. -/
structure IdealModel : Type 1 where
  {Point Answer : ℕ → Type}
  [fintypePoint : ∀ n, Fintype (Point n)] [decidableEqPoint : ∀ n, DecidableEq (Point n)]
  [layoutPoint : ∀ n, Layout (Point n)]
  [fintypeAnswer : ∀ n, Fintype (Answer n)] [decidableEqAnswer : ∀ n, DecidableEq (Answer n)]
  [layoutAnswer : ∀ n, Layout (Answer n)] [groupAnswer : ∀ n, AddCommGroup (Answer n)]
  law : ∀ n, Law (Point n → Answer n)

open IdealModel in
attribute [instance] fintypePoint decidableEqPoint layoutPoint fintypeAnswer decidableEqAnswer layoutAnswer groupAnswer

/-- A random function from `ℓ(n)` bits to `n` bits. -/
@[reducible] def oracleModel (ℓ : Polynomial ℕ) : IdealModel := ⟨fun n => randomOracle (Word (ℓ.eval n)) (Word n)⟩

/-- A random function that reads the name of a round, of `k` bits, a key of `κ(n)` bits, and a word. -/
@[reducible] def roundsModel (k : ℕ) (κ : Polynomial ℕ) : IdealModel :=
  ⟨fun n => randomOracle (Word k × Word (κ.eval n) × Word n) (Word n)⟩

/-- An ideal cipher with keys of `κ(n)` bits and blocks of `2n` bits. -/
@[reducible] def cipherModel (κ : Polynomial ℕ) : IdealModel :=
  ⟨fun n => idealCipher (Word (κ.eval n)) (Word n × Word n)⟩

/-- A random permutation of `2n` bits. -/
@[reducible] def permutationModel : IdealModel := ⟨fun n => randomPermutation (Word n × Word n)⟩

namespace IdealModel
variable (A B : IdealModel)

/-- The query register and the response register. -/
abbrev Query (n : ℕ) : Type := A.Point n × A.Answer n

/-- The queries are all the bit strings of a length that is easy to compute. The four models above are of this kind, so
every circuit acts on their queries as a unitary. -/
class OnStrings : Prop where
  full (n : ℕ) : Function.Bijective (Layout.bits (α := A.Query n))
  polyTime_width : PolyTime fun n => width (A.Query n)

/-- A way to make a function with the interface of `B` from a function with the interface of `A`. -/
abbrev Map : Type := ∀ n, (A.Point n → A.Answer n) → B.Point n → B.Answer n

/-- The construction is a classical reversible circuit with queries to `A`, which is written in polynomial time. -/
def Computed (build : A.Map B) : Prop :=
  ∃ circuit : ℕ → Code × ℕ, PolyTime circuit ∧ ∀ n f, (circuit n).1.Computes (circuit n).2 f (build n f)

/-! ## Strong quantum indifferentiability (Definition 7.11) -/

/-- One efficient simulator keeps the advantage negligible for every polynomial number of queries. -/
def StronglyIndifferentiable (build : A.Map B) : Prop :=
  ∃ S : ℕ → UniversalSimulator, UniversalSimulator.Generated S ∧
    ∀ q, PolyBounded q → ∃ ε, Negligible ε ∧ ∀ n D, D.queries ≤ q n →
      (Construction.mk (A.law n) (B.law n) (build n)).measuredAdvantage ((S n).withOracle (q n)) D ≤ ε n

/-- `B` has a strongly indifferentiable polynomial-time construction from `A`. -/
def Yields : Prop := ∃ build, A.Computed B build ∧ A.StronglyIndifferentiable B build

/-! ## Single-stage games

A game contains the scheme and its challenger. It queries the object that the scheme uses, and it calls one attacker,
who keeps her state from each call to the next and cannot be rewound. It measures which of the two it addresses. The
game has unlimited time, so it can pose hard problems and hand over advice. An efficient attacker has the same form as a
universal simulator: she is a sequence of circuits with queries, one for each call. Her gates are the standard
universal set, with Hadamard, Toffoli and T. -/

/-- A game for the model `B`. It accepts if the attacker wins. -/
structure Game : Type 1 where
  /-- The number of qubits that pass between the game and the attacker in a call. -/
  length : ℕ → ℕ
  polyTime_length : PolyTime length
  play : ∀ n, QueryAlgorithm ((Fin (length n) → Bool) ⊕ B.Query n) Bool
  polyBounded_queries : PolyBounded fun n => (play n).queries

variable {B} in
/-- The probability that the attacker wins, if she queries `A` and the game uses what `build` makes of `A`. -/
def Game.success (game : B.Game) (A : IdealModel) (build : A.Map B) (attacker : ℕ → UniversalSimulator) (n : ℕ) : ℝ :=
  (A.law n).ex fun f =>
    measuredAcceptance (game.play n) ((attacker n).withOracle (game.play n).queries f) (standardOracle (build n f))

/-- In every game, an efficient attacker on the construction gives an efficient attacker on `B` itself whose
success differs negligibly. So a scheme that is secure with `B` stays secure with the construction. -/
def PreservesSecurity (build : A.Map B) : Prop :=
  ∀ (game : B.Game) attacker, UniversalSimulator.Generated attacker →
    ∃ attacker', UniversalSimulator.Generated attacker' ∧
      Negligible fun n => game.success A build attacker n - game.success B (fun _ E => E) attacker' n

end IdealModel

/-- The Feistel network whose round `i` hashes `name i`, the key and half of the block with one random oracle `H`. -/
def namedFeistel {r k : ℕ} (κ : Polynomial ℕ) (name : Fin r → Word k) : (roundsModel k κ).Map (cipherModel κ) :=
  fun _ H => feistel fun (i, z) => H (name i, z)

end QuantumIdealCipher
