import QuantumMerkle.Definitions.Protocols
import Shared.Complexity.Definitions.WordMachine

/-!
# Classical parties on a random-access machine (Section 3.1)

The parties of this paper ask their queries in a constant number of batches. So no new machine is needed: a party is a list
of ordinary word RAMs, with words of logarithmic length, and the oracle answers between one and the next. This is a special
case of a random-access machine with an oracle, so an upper bound here is an upper bound there.
-/

noncomputable section
namespace QuantumMerkle
open Cryptography Complexity.WordRAM

variable {a b : ℕ}

/-- A string as the input or output of a machine, with one bit in each word. -/
def bits (s : Str a) : List ℕ := List.ofFn fun i => (s i).val

/-- `Computes H stages x y q t`: with the oracle `H`, the stages turn the input `x` into the output `y`, using at most `q`
queries and time `t`. Each stage but the last prints a batch of queries, and the answers are appended to the input. A stage
pays for its steps and for the length of its input, so every bit of a query and of its answer is paid for. -/
inductive Computes (H : Str a → Str b) : List Machine → List ℕ → List ℕ → ℕ → ℕ → Prop
  | last {M : Machine} {x y : List ℕ} {steps q t : ℕ} :
      M.Outputs x y steps → x.length + steps ≤ t → Computes H [M] x y q t
  | batch {M : Machine} {rest : List Machine} {x y : List ℕ} {steps q t q' t' : ℕ} (queries : List (Str a)) :
      M.Outputs x (queries.flatMap bits) steps →
      Computes H rest (x ++ (queries.map H).flatMap bits) y q' t' →
      queries.length + q' ≤ q → x.length + steps + t' ≤ t → Computes H (M :: rest) x y q t

/-- When `r` uniform bits are appended to the input `x`, the output has exactly the law `μ`. The bounds on queries and time
hold whatever these bits are. -/
def Draws (H : Str a → Str b) (stages : List Machine) (r : ℕ) (x : List ℕ) (μ : Law (List ℕ)) (q t : ℕ) : Prop :=
  ∃ y : Str r → List ℕ, law y = μ ∧ ∀ coins, Computes H stages (x ++ bits coins) (y coins) q t

/-- The numbers of bits in a query, in the first message, in Alice's memory and in the second message. -/
structure Lengths where
  (query first memory second : ℕ)

/-- A protocol in which everything is a string of bits. Keys and oracle outputs have `b` bits. -/
abbrev BitProtocol (b : ℕ) (L : Lengths) : Type := Protocol (Str L.query) b (Str L.first) (Str L.memory) (Str L.second)

/-- Programs for the three steps of a protocol. -/
structure Programs where
  (aliceSends bobReplies aliceFinishes : List Machine)
  /-- A program that prints the lengths of all the strings, so that these carry no advice. -/
  lengths : Machine

/-- Given the numbers `parameters`, the programs carry out the protocol `P`. Whatever the oracle, the coins and the messages
are, each party makes at most `q` queries and takes time at most `t`. For Alice this is the total of her two steps.
Printing the lengths beforehand takes at most another `t`. -/
def Programs.Run (π : Programs) (parameters : List ℕ) {L : Lengths} (P : BitProtocol b L) (q t : ℕ) : Prop :=
  ∃ coinsA coinsB q₁ q₂ t₁ t₂ : ℕ, q₁ + q₂ ≤ q ∧ t₁ + t₂ ≤ t ∧ 0 < L.query ∧
    π.lengths.Outputs parameters [b, L.query, L.first, L.memory, L.second, coinsA, coinsB] t ∧ ∀ H,
    Draws H π.aliceSends coinsA parameters ((P H).gen.map fun r => bits r.1 ++ bits r.2) q₁ t₁ ∧
    (∀ first, Draws H π.bobReplies coinsB (parameters ++ bits first)
      (((P H).encaps first).map fun r => bits r.1 ++ bits r.2) q t) ∧
    ∀ memory second, ∃ key, (P H).decaps memory second = some key ∧
      Computes H π.aliceFinishes (parameters ++ bits memory ++ bits second) (bits key) q₂ t₂

/-- The programs carry out `P`, once its queries, messages and memory are written in bits. -/
def Programs.RunInBits (π : Programs) (parameters : List ℕ) {X M₁ Mem M₂ : Type} (P : Protocol X b M₁ Mem M₂)
    (q t : ℕ) : Prop :=
  ∃ (L : Lengths) (query : Format X (Str L.query)) (first : Format M₁ (Str L.first)) (memory : Format Mem (Str L.memory))
    (second : Format M₂ (Str L.second)), π.Run parameters (L := L) (P.written query first memory second) q t

end QuantumMerkle
