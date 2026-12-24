import QuantumLubyRackoff.Statements
import Shared.Quantum.Definitions.Efficient

/-! # Pseudorandom round functions

Corollary 13.1 is a reduction, so here the attacker's gates are counted along with its queries. An efficient attacker is a
family of quantum circuits of polynomial size, one for each `n`, whose qubits all start in |0⟩. -/

noncomputable section
namespace QuantumLubyRackoff
open Equiv Shared.Quantum
open Complexity (Bits Idx Coded HasCirc)
open Cryptography (Polynomially Efficient)

/-! ## Attackers that are circuits

An element `x` of a type with `Bits X` is written as the string `toBools x`, on qubits that are named by `Idx X`. A pair
is written as its two parts, and the number of a round is written in binary, so three of the strings for `Fin 5` are unused. -/

section
variable {gates : Set QGate} {X Y : Type} [Bits X] [Bits Y]

attribute [local instance] Fintype.ofFinite in
/-- The gate |x, y⟩ ↦ |x, y ⊕ O x⟩. It does nothing if its first qubits do not spell an element of `X`. -/
def oracleGate (O : X → Y) : Op (Idx X ⊕ Idx Y → Bool) :=
  xorOracle (Function.extend toBools (fun x => toBools (O x)) fun _ _ => false)

variable (gates X Y) in
/-- A quantum circuit with gates from the set `gates` and calls to one oracle from `X` to `Y`. It has no input and one bit
of output. Its `size` counts its gates, its calls and its qubits. -/
abbrev CircuitAttacker : Type := OracleCircuitAlgorithm gates (fun _ : Unit => Idx X ⊕ Idx Y) Empty Unit

def circuitAccepts (D : CircuitAttacker gates X Y) (world : Law (X → Y)) : ℝ :=
  world.ex fun O => D.prob (fun _ => oracleGate O) Empty.elim fun output => output () = true

def circuitAdvantage (D : CircuitAttacker gates X Y) (real ideal : Law (X → Y)) : ℝ :=
  |circuitAccepts D real - circuitAccepts D ideal|

variable [Finite X] [Finite Y] [Nonempty Y]

/-- The advantage against a pseudorandom function. We give a keyed function by its distribution `F` under a random key. -/
def prfAdvantage (F : Law (X → Y)) (D : CircuitAttacker gates X Y) : ℝ := circuitAdvantage D F (unif (X → Y))

/-- The advantage against a pseudorandom permutation. -/
def prpAdvantage (E : Law (Perm X)) (D : CircuitAttacker gates X X) : ℝ :=
  circuitAdvantage D (E.map fun π => ⇑π) ((unif (Perm X)).map fun π => ⇑π)

/-- The advantage against a strong pseudorandom permutation, which may be queried in both directions. -/
def strongPrpAdvantage (E : Law (Perm X)) (D : CircuitAttacker gates (Bool × X) X) : ℝ :=
  circuitAdvantage D (E.map bothWays) ((unif (Perm X)).map bothWays)

end

/-- Circuits of size polynomial in `n` have negligible advantage in the game with the security parameter `n`. -/
def QuantumSecure (gates : Set QGate) {X Y : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Bits (Y n)]
    (game : ∀ n, CircuitAttacker gates (X n) (Y n) → ℝ) : Prop :=
  Polynomially fun n S ε => ∀ D, D.size ≤ S → game n D ≤ ε

/-! ## Corollary 13.1 -/

/-- The Feistel network with the round functions `F (i, ·)`. -/
def keyedNetwork {n r : ℕ} (F : Law (Fin r × Word n → Word n)) : Law (Perm (Block n)) :=
  F.map fun f => feistel (Function.curry f)

/-- An attacker with `q` queries against five rounds gives an attacker against `F`, the same for every `F`, with `9 q`
queries, O(q n) more gates and O(q n) more qubits. -/
def FiveRoundReduction : Prop :=
  ∃ c : ℕ, ∀ gates, IsGateSet gates → ∀ n ≥ 1, ∀ D : CircuitAttacker gates (Bool × Block n) (Block n),
    let q := D.circuit.queries
    ∃ D' : CircuitAttacker gates (Fin 5 × Word n) (Word n), D'.circuit.queries ≤ 9 * q ∧
      D'.circuit.length ≤ D.circuit.length + c * q * n ∧ D'.ancillas ≤ D.ancillas + c * q * n ∧
      ∀ F, strongPrpAdvantage (keyedNetwork F) D - fiveRoundBound n q ≤ prfAdvantage F D'

/-- The same for four rounds and forward queries, with `7 q` queries. -/
def FourRoundReduction : Prop :=
  ∃ c : ℕ, ∀ gates, IsGateSet gates → ∀ n ≥ 1, ∀ D : CircuitAttacker gates (Block n) (Block n),
    let q := D.circuit.queries
    ∃ D' : CircuitAttacker gates (Fin 4 × Word n) (Word n), D'.circuit.queries ≤ 7 * q ∧
      D'.circuit.length ≤ D.circuit.length + c * q * n ∧ D'.ancillas ≤ D.ancillas + c * q * n ∧
      ∀ F, prpAdvantage (keyedNetwork F) D - fourRoundBound n q ≤ prfAdvantage F D'

/-- Five rounds of a quantum-secure pseudorandom function are a strong quantum-secure pseudorandom permutation. -/
def FiveRoundsStrongPRP : Prop :=
  ∀ gates, IsGateSet gates → ∀ F : ∀ n, Law (Fin 5 × Word n → Word n),
    QuantumSecure gates (fun n => prfAdvantage (F n)) → QuantumSecure gates fun n => strongPrpAdvantage (keyedNetwork (F n))

/-- Four rounds are a quantum-secure pseudorandom permutation. -/
def FourRoundsPRP : Prop :=
  ∀ gates, IsGateSet gates → ∀ F : ∀ n, Law (Fin 4 × Word n → Word n),
    QuantumSecure gates (fun n => prfAdvantage (F n)) → QuantumSecure gates fun n => prpAdvantage (keyedNetwork (F n))

/-- If one machine computes `F` in polynomial time from its key, then one computes the network and its inverse. -/
def NetworkEfficient : Prop :=
  ∀ (r : ℕ) (Key : ℕ → Type) [∀ n, Coded (Key n)] (F : ∀ n, Key n → Fin r × Word n → Word n),
    Efficient (fun n => Function.uncurry (F n)) →
      Efficient fun n => Function.uncurry fun k => bothWays (feistel (Function.curry (F n k)))

/-! ## One round fewer is not enough

The attacks on three and four Feistel rounds are circuits of polynomial size. -/

/-- Three rounds are not a quantum-secure pseudorandom permutation, whatever the function `F`. -/
def ThreeRoundsNotPRP : Prop :=
  ∀ gates, IsGateSet gates → ∀ F : ∀ n, Law (Fin 3 × Word n → Word n),
    ¬QuantumSecure gates fun n => prpAdvantage (keyedNetwork (F n))

/-- Four rounds are not a strong one. -/
def FourRoundsNotStrongPRP : Prop :=
  ∀ gates, IsGateSet gates → ∀ F : ∀ n, Law (Fin 4 × Word n → Word n),
    ¬QuantumSecure gates fun n => strongPrpAdvantage (keyedNetwork (F n))

/-! ## Other ways to key the rounds

In these two statements the reduction computes some of the rounds by itself, so those must have small circuits. -/

/-- Whatever the key, `F n` has a Boolean circuit of size polynomial in `n`. -/
def SmallCircuits (F : ∀ n, Law (Word n → Word n)) : Prop := ∃ c : ℕ, ∀ n, ∀ f ∈ (F n).support, HasCirc f (n ^ c + c)

/-- The same conclusions hold for a pseudorandom function on `n` bits that has an independent key in every round. -/
def IndependentRoundKeys : Prop :=
  ∀ gates, IsGateSet gates → ∀ F, SmallCircuits F → QuantumSecure gates (fun n => prfAdvantage (F n)) →
    QuantumSecure gates (fun n => strongPrpAdvantage (network fun _ : Fin 5 => F n)) ∧
    QuantumSecure gates fun n => prpAdvantage (network fun _ : Fin 4 => F n)

/-- The remark after Corollary 13.1: three evaluations of a pseudorandom function are enough, between two functions that
are drawn independently from an XOR-universal family `H`, such as the multiplications by field elements. -/
def UniversalOuterRounds : Prop :=
  ∀ gates, IsGateSet gates → ∀ H, SmallCircuits H → (∀ n, XorUniversal (H n)) → ∀ F : ∀ n, Law (Fin 3 × Word n → Word n),
    QuantumSecure gates (fun n => prfAdvantage (F n)) → QuantumSecure gates fun n => strongPrpAdvantage <|
      ((H n).prod (H n)).bind fun (h, h') => (F n).map fun f => feistel ![h, f.curry 0, f.curry 1, f.curry 2, h']

end QuantumLubyRackoff
