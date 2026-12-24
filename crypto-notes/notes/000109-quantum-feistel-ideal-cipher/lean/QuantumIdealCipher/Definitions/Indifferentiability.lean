import QuantumIdealCipher.Definitions.Ciphers

/-! # The real world and the ideal world

A distinguisher has two interfaces. In the real world they lead to a primitive and to the construction built on it. In
the ideal world they lead to a simulator and to the ideal object. Every oracle is the unitary |x, y⟩ ↦ |x, y + f x⟩.
Query algorithms and simulators (Definition 7.4) are those of the shared library. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker

/-- A way to build, from the ideal object `primitive`, a function that should pass for the ideal object `target`. -/
structure Construction (X Y X' Y' : Type) where
  primitive : Law (X → Y)
  target : Law (X' → Y')
  build : (X → Y) → X' → Y'

/-- `r` Feistel rounds on a random oracle, with keys of `κ` bits and blocks of `2n` bits. -/
def feistelNetwork (r n κ : ℕ) :
    Construction (Fin r × Word κ × Word n) (Word n) (Bool × Word κ × (Word n × Word n)) (Word n × Word n) :=
  ⟨randomOracle _ _, idealCipher _ _, feistel⟩

/-- `r` Even–Mansour rounds on `r` independent random permutations, with keys and blocks of `n` bits. -/
def evenMansourCipher (r n : ℕ) : Construction (Bool × Fin r × Word n) (Word n) (Bool × Word n × Word n) (Word n) :=
  ⟨idealCipher _ _, idealCipher _ _, evenMansour⟩

/-! ## Distinguishers that measure which interface they query (Definition 7.8) -/

section Measured
variable {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
  (D : QueryAlgorithm (Q ⊕ R) Bool) (S : StatefulOracle Q) (O : Op R)

/-- Before each query, `D` measures whether it goes to `S` (`true`) or to `O`. This is the part of the state in which
these measurements had the listed outcomes, latest first. `S` counts only the queries that it receives. -/
def measuredState : List Bool → Ket (((Q ⊕ R) × D.Work) × S.Memory)
  | [] => tensor D.start S.start
  | b :: earlier =>
    D.step earlier.length ⊗ₖ (1 : Op S.Memory) *ᵥ onOuter ((S.beside O).call (earlier.count true)) *ᵥ
      proj (fun z => z.1.1.isLeft = b) *ᵥ measuredState earlier

/-- The probability that `D` accepts if it makes these measurements. -/
def measuredAcceptance : ℝ :=
  ∑ outcomes : Fin D.queries → Bool, outcomeProb (measuredState D S O (List.ofFn outcomes)) fun z => D.output z.1 = true

/-- An oracle that remembers nothing. -/
@[reducible] def memoryless (O : Op Q) : StatefulOracle Q :=
  { Memory := Unit, start := ket (), call := fun _ => O ⊗ₖ 1 }

end Measured

/-! ## Advantage -/

namespace Construction
variable {X Y X' Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] [AddCommGroup Y']
  (con : Construction X Y X' Y') (simulator : (X' → Y') → StatefulOracle (X × Y))
  (D : QueryAlgorithm ((X × Y) ⊕ (X' × Y')) Bool)

/-- **Definition 7.5.** The advantage of `D`, if `simulator E` is the simulator with its queries answered by `E`. Every
part of a query, including the choice of the interface, may be in superposition. -/
def advantage : ℝ :=
  |con.primitive.ex (fun F => D.acceptance (either (standardOracle F) (standardOracle (con.build F)))) -
    con.target.ex fun E => D.probAgainst ((simulator E).beside (standardOracle E)) (· = true)|

/-- The advantage of `D` if it measures the choice of the interface before each query, in both worlds. -/
def measuredAdvantage : ℝ :=
  |con.primitive.ex (fun F => measuredAcceptance D (memoryless (standardOracle F)) (standardOracle (con.build F))) -
    con.target.ex fun E => measuredAcceptance D (simulator E) (standardOracle E)|

/-- Some simulator that makes at most `perCall` queries in each call keeps the advantage of every distinguisher with `q`
queries down to `ε`. -/
def Indifferentiable (q perCall : ℕ) (ε : ℝ) : Prop :=
  ∃ S : Simulator (X × Y) (X' × Y'), S.queries ≤ perCall ∧
    ∀ D, D.queries ≤ q → con.advantage (fun E => S.withOracle (standardOracle E)) D ≤ ε

end Construction
end QuantumIdealCipher
