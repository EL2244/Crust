import ShannonKEM.Definitions.QuantumAttackers
import ShannonKEM.Statements.BasicScheme
import ShannonKEM.Statements.Classical
import Shared.Cryptography.Definitions.NoisyEquations
/-!
# Tests of the definitions

These are not results of the paper. They show that the models behave as a reader expects.
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical

/-- Every function of finitely many bits has a circuit. -/
def EveryFunctionHasACircuit : Prop :=
  ∀ (In Out : Type) [Finite In] [Nonempty In] [Finite Out] (f : Bits In → Bits Out),
    ∃ C : Circuit In Out, C.eval = f

/-- The scheme is not secure for a trivial reason: a program that tries every message wins the
game. -/
def GameCanBeWon : Prop :=
  ∀ P ∈ [shannonKEM1, shannonKEM3, shannonKEM5], ∀ (X : P.Implementation) (h d : ℕ),
    ∃ E : ClassicalProgram (P.attackerQueries h d) (P.Challenge 1) Unit,
      99 / 100 ≤ X.advantage E.accepts

/-- An attacker with coins does no better than with the best coins built in. -/
def CoinsDoNotHelp : Prop :=
  ∀ (P : Params) (X : P.Implementation) (S h d : ℕ) (Ω : Type) (coins : Law Ω)
    (accepts : Ω → (P.attackerQueries h d).Oracles → Bits (P.Challenge S) → ℝ),
    ∃ best, X.advantage (fun O y => coins.ex (accepts · O y)) ≤ X.advantage (accepts best)

/-- The assumptions are a matter of cost. They hold at cost 0, and if the syndrome is long enough to
determine the errors, they fail at some cost. -/
def HardnessDependsOnCost : Prop :=
  ∀ p : SD, 0 < p.t → p.t < p.n → p.IsHard 0 ∧ (∀ Ξ maxDepth, p.IsQuantumHard Ξ 0 maxDepth) ∧
    (2 * p.n.choose p.t ≤ 2 ^ p.r → ∃ W, ¬ p.IsHard W)

/-- A program learns nothing about the errors beyond its instance. If the syndrome is too short to
determine them, which is not the case in the scheme, both assumptions hold at every cost. -/
def AssumptionsCanHold : Prop :=
  ∀ p : SD, 2 * 2 ^ p.r < p.n.choose p.t → ∀ Ξ W maxDepth, p.IsHard W ∧ p.IsQuantumHard Ξ W maxDepth

/-- The hypotheses of the square-root bound can be met, with a small right-hand side. -/
def SquareRootBoundIsNotVacuous : Prop :=
  ∃ (D : Basic.Dimensions) (W : ℝ) (G : ℕ), D.Admissible ∧ D.Assumption W G ∧ D.Φ₀ * (2 * G) / W ≤ 1 / 2 ^ 23

/-- The instances of the assumption are those of syndrome decoding in the shared library. -/
def SameProblemAsTheLibrary : Prop :=
  ∀ (p : SD) outputs, p.t ≤ p.n → p.success outputs =
    (Cryptography.syndromeDecoding p.r (Cryptography.fixedWeight p.n p.t)).ex fun ((H, s), e) =>
      outputs ((fun (i, j) => H i j) ⧺ s) e

/-- The symbols of both polynomials, and the numbers of the slots, form fields. -/
def SymbolsFormFields : Prop :=
  ∀ C ∈ [code1, code3, code5], Irreducible (ReedSolomon.modulus C.first.h C.first.poly) ∧
    Irreducible (ReedSolomon.modulus C.second.h C.second.poly) ∧
    Irreducible (ReedSolomon.modulus C.b C.p)

/-- Guessing the errors does not refute the assumption. -/
def GuessingDoesNotDecode : Prop :=
  ∀ (p : SD) guess, p.success (fun _ e => if e = guess then 1 else 0) ≤ 1 / p.n.choose p.t

/-- The two square-root bounds, for all dimensions and for the scheme's, speak of the same
transcripts. -/
def SameTranscripts : Prop :=
  ∀ (P : Params) (c : ℕ), P.realTranscript = Basic.Dimensions.realTranscript ⟨P.k, P.t, P.ℓA, P.ℓB, c⟩

/-- They also speak of the same numbers, and of the same decoding problem. -/
def SameDimensions : Prop :=
  Basic.dimensions1 = ⟨shannonKEM1.k, shannonKEM1.t, shannonKEM1.ℓA, shannonKEM1.ℓB, 216⟩ ∧
    classicalLevel1.problem = ⟨Basic.dimensions1.n, Basic.dimensions1.r, Basic.dimensions1.t⟩

/-- The outputs of a quantum program have a probability distribution. -/
def QuantumProgramsAreNormalized : Prop :=
  ∀ (I : QuantumInterface) (In : Type) (n : ℕ) (M : QuantumProgram I In (Fin n)) O x,
    (∀ y, 0 ≤ M.prob O x y) ∧ ∑ y, M.prob O x y = 1

/-- Classical programs are quantum programs, so the quantum assumption implies the classical one. -/
def QuantumHardnessImpliesClassical : Prop :=
  ∀ (p : SD) (Ξ W maxDepth : ℝ), 0 ≤ Ξ → 0 ≤ maxDepth → p.IsQuantumHard Ξ W maxDepth → p.IsHard W

/-- Every classical attacker is a quantum attacker of the same cost. So the quantum game can be won too. -/
def ClassicalAttackersAreQuantum : Prop :=
  ∀ (L : QuantumLevel) (S : ℕ)
    (E : ClassicalProgram (L.params.attackerQueries hashGates L.d) (L.params.Challenge S) Unit),
    ∃ E' : L.Attacker S, E'.classicalCost = E.cost ∧ E'.gates = 0 ∧ E'.accepts = E.accepts

/-- A larger margin, or a smaller depth, is a weaker assumption. -/
def LargerMarginsAssumeLess : Prop :=
  ∀ (L : QuantumLevel) (margin margin' D D' : ℕ), margin ≤ margin' → D' ≤ D →
    L.Assumption margin D → L.Assumption margin' D'

/-- A function of one bit, whose evaluation costs 100. -/
abbrev oneBitFunction : QuantumInterface :=
  { Kind := Unit, Query := fun _ => Unit, Answer := fun _ => Unit, cost := fun _ => 100
    hash := (), hashLayers := 1 }

/-- Amplitudes interfere. Deutsch's algorithm is a one-circuit program that finds `f 0 + f 1` with
one query, two gates and a measurement. -/
def DeutschAlgorithm : Prop :=
  ∃ E : QuantumProgram oneBitFunction Empty Unit,
    E.IsOneCircuit ∧ E.gates = 103 ∧ E.depth = 4 ∧ E.classicalCost = 4 ∧
    ∀ f : Bit → Bit, E.prob (fun _ q _ => f (q ())) nofun (fun _ => f 0 + f 1) = 1

end ShannonKEM.KEM
