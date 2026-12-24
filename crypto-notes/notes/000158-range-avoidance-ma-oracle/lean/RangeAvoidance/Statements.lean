import RangeAvoidance.Definitions

/-!
# What is proved

The results of *Range Avoidance with a Merlin–Arthur Oracle*. None of them rests on a hypothesis.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Filter

/-! ## The algorithm and the lower bound -/

/-- **Theorem 1.1.** A deterministic polynomial-time algorithm with a Merlin–Arthur oracle solves range avoidance, and
names the same string however the borderline questions are answered. -/
def MainTheorem : Prop := ∃ f : Instance → List F2, SolvesAvoidance f ∧ InFP prMA f

/-- **Corollary 1.2.** Some language in `E ^ prMA` needs more than `2 ^ m / m` gates at every large length `m`. -/
def HardLanguage : Prop := ∃ L ∈ ELoose prMA, ∀ᶠ m in atTop, ¬InSize .binary (atLength L m) (2 ^ m / m)

/-! ## The power of the oracle -/

/-- **Corollary 5.1(a).** With an oracle for satisfiability, any solution of range avoidance can stand in for a
Merlin–Arthur oracle. A solution in `FP ^ prMA`, such as that of Theorem 1.1, has exactly the same power. -/
def SamePower : Prop := ∀ f, SolvesAvoidance f → PLoose prMA ⊆ PSatAnd f ∧ (InFP prMA f → PSatAnd f = PLoose prMA)

/-- **Section 5.1.** The simulation in part (a) is the same for all solutions, so the languages that reduce to range
avoidance with the help of satisfiability are those of `P ^ prMA`. -/
def OneReduction : Prop := PSatAvoid = PLoose prMA

/-- **Corollary 5.1(b).** Range avoidance has a solution in `FP ^ NP` if and only if `P ^ NP = P ^ prMA`. -/
def WithoutCoins : Prop := (∃ f, SolvesAvoidance f ∧ InFPNP f) ↔ PWith NP = PLoose prMA

/-- **Corollary 5.1(c).** `P ^ prMA` has a complete language under many-one reductions in polynomial time. -/
def CompleteLanguage : Prop := ∃ L ∈ PLoose prMA, HardFor (PLoose prMA) L

/-! ## The proof does not look inside the circuit -/

/-- **Remark 8.18.** The missing string of Theorem 1.1 depends only on the function that the circuit computes. Relative to
every oracle `A`, the same string is found from a circuit with oracle gates. -/
def Relativizes : Prop := ∃ f : ∀ N, (Str N → Str (N + 1)) → List F2, (∀ N G, Misses G (f N G)) ∧
  InFP prMA (fun G : Instance => f G.1 G.2.run) ∧ ∀ A, InFP (prMAWith A) fun G : OracleInstance => f G.1 (G.run A)

/-- **Remark 8.18, for all oracles at once.** One machine serves for every oracle, and its questions are circuits with
oracle gates. A black box is the case of a circuit that reads the bits of its values from the oracle. -/
def OneMachine : Prop := ∃ f : ∀ N, (Str N → Str (N + 1)) → List F2, (∀ N G, Misses G (f N G)) ∧
  ∃ M : OracleAlgorithm OracleInstance OracleVerifier Bool (List F2), M.IsPolyTime ∧
    ∀ A O, (oracleCircuitProblem A).SolvedBy O → ∀ G, M.run O G = f G.1 (G.run A)

/-- **Section 11.** Corollary 1.2 holds relative to every oracle. -/
def HardLanguageRelativizes : Prop :=
  ∀ A : Lang, ∃ L ∈ ELoose (prMAWith A), ∀ᶠ m in atTop, ¬InOracleSize A (atLength L m) (2 ^ m / m)

/-- **Section 12.** With polynomially many probes and questions, an algorithm names one missing string of any function,
whatever the answers to the borderline questions. -/
def BlackBox : Prop := ∃ c, ∀ N, ∃ M : BlackBoxAlgorithm (Str N) (Str (N + 1)),
  M.AtMost (poly c N) (poly c N) (poly c N) ∧ M.Short (poly c N) ∧
    ∀ G, ∃ y ∉ Set.range G, ∀ y', M.MayOutput G y' ↔ y' = y

/-! ## Such a proof cannot avoid borderline questions -/

/-- **Proposition 12.3.** For `k` algorithms of `q` queries each, with `(7 q ^ 2) ^ k ≤ 2 ^ N`, there is one function on which
each of them asks a borderline question or names a string in the range. -/
def BorderlineNeeded : Prop := ∀ N B q k : ℕ, 2 ≤ q → (7 * q ^ 2) ^ k ≤ 2 ^ N →
  ∀ M : Fin k → BlackBoxAlgorithm (Str N) (Str B), (∀ i, (M i).AtMost q q q) →
    ∃ G, ∀ i y, (M i).SmartlyOutputs G y → y ∈ Set.range G

/-- **Section 5.2.** In particular, for large `N`, a correct algorithm with polynomially many probes and questions asks a
borderline question about some function. -/
def NoSmartAlgorithm : Prop := ∀ c, ∀ᶠ N in atTop, ∀ M : BlackBoxAlgorithm (Str N) (Str (N + 1)),
  M.AtMost (poly c N) (poly c N) (poly c N) → (∀ G y, M.MayOutput G y → y ∉ Set.range G) → ∃ G, ∀ y, ¬M.SmartlyOutputs G y

/-- **Section 5.2, for machines.** Relative to some oracle, every polynomial-time machine has an instance on which it asks a
borderline question or fails to name a missing string. So Theorem 1.1 with smart access does not relativize. -/
def NoSmartMachine : Prop := ∃ A, ∀ M : OracleAlgorithm OracleInstance OracleVerifier Bool (List F2), M.IsPolyTime →
  ∃ G, ∀ O, (oracleCircuitProblem A).SolvedBy O → Misses (G.run A) (M.run O G) → ∃ k < M.rounds G,
    M.query G (M.answers O G k) ∉ (oracleCircuitProblem A).yes ∪ (oracleCircuitProblem A).no

/-- **Proposition 5.2.** Relative to some oracle, exponential time with smart access to `prMA` and `⌊j log m⌋` bits of
advice has circuits of size `O(m ^ (j + 3))`. -/
def OracleAgainstSmartAccess : Prop := ∀ j : ℕ, ∃ A : Lang, ∀ L ∈ ESmart (prMAWith A) fun m => Nat.log 2 (m ^ j),
  ∃ c, ∀ᶠ m in atTop, InOracleSize A (atLength L m) (c * m ^ (j + 3))

/-- **Section 5.2.** So the theorem of Ren and Williams, a bound `Ω(2 ^ m / m)` at infinitely many lengths with smart access
and one bit of advice, fails relative to some oracle. -/
def SmartBoundDoesNotRelativize : Prop := ∃ A : Lang, ∀ L ∈ ESmart (prMAWith A) fun _ => 1,
  ∃ c, ∀ᶠ m in atTop, InOracleSize A (atLength L m) (c * m ^ 4)

/-! ## Some solution, from spot checks -/

/-- **Proposition 7.1.** For a circuit from `N` bits to `2 N`, a missing string that may depend on the oracle is found with
`6 N` questions. -/
def SomeSolution : Prop :=
  ∃ Q ∈ prMA, ∃ M : OracleAlgorithm (Σ N, Netlist (Fin N) (Fin (2 * N))) (List Bool) Bool (List F2), M.IsPolyTime ∧
    ∀ N G, 2 ≤ N → M.rounds ⟨N, G⟩ ≤ 6 * N ∧ ∀ O, Q.SolvedBy O → Misses G.run (M.run O ⟨N, G⟩)

end RangeAvoidance
