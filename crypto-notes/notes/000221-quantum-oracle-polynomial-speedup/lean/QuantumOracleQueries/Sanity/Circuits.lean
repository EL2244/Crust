import QuantumOracleQueries.Fakes.Circuits
import QuantumOracleQueries.Sanity.ClassicalQueries
import Shared.Quantum.Algorithms.Classical
import Shared.Quantum.Circuits.Queries

/-!
# Tests of the two kinds of quantum attacker

A circuit is a quantum query algorithm with as many queries, and so is an algorithm with classical queries. The more general query
of a quantum query algorithm costs two of the usual kind. The definitions also give the expected answers in a small game,
where one query wins and no query is no better than guessing.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Function Shared.Quantum

variable {G : AlgebraicGates} {n m S : ℕ}

/-! ## Circuits and query algorithms -/

/-- A circuit guesses either bit with the probability that quantum mechanics gives it. -/
theorem QuantumCircuit.mass_run (A : QuantumCircuit G n m S 1) (a : BitString S) (H : Oracle n m) (c : Bool) :
    (A.run a H).mass c = A.outputProb a H fun _ => c := by
  rw [run_eq]
  refine (A.pr_attack a H (·.getD 0 false = c)).trans ?_
  simp [outputProb, oneBit_eq_iff]

/-- A circuit that makes a query has at least `n + m` qubits. So a circuit with at most `t` gates and qubits has size at most
`2 t`, and `n + m + S ≤ 2 t`, as `ShortDescriptions` asks. -/
theorem QuantumCircuit.lengths_le_qubits {ℓ : ℕ} (A : QuantumCircuit G n m S ℓ) (asks : 1 ≤ A.queries) :
    n + m ≤ S + A.ancillas := by
  obtain ⟨_ | ⟨_, wires⟩, -, isQuery⟩ := List.countP_pos_iff.1 asks
  · exact absurd isQuery Bool.false_ne_true
  · simpa using Fintype.card_le_of_embedding wires

/-- Every circuit is a query algorithm whose query is the usual `|i, y⟩ ↦ |i, y ⊕ H i⟩`. So Theorem 6.1(a) and Proposition 7.1
apply to circuits. -/
theorem QuantumCircuit.exists_queryAlgorithm (A : QuantumCircuit G n m S 1) (a : BitString S) :
    ∃ B : QuantumQueryAlgorithm (BitString n) (BitString m) Bool, B.queries = A.queries ∧ B.run = A.run a := by
  let add (y z : BitString m) : BitString m := fun j => xor (z j) (y j)
  have unitary (y : BitString m) : IsUnitary (basisMap (add y)) :=
    isIsometry_basisMap (Involutive.injective fun z => funext fun j => by simp [add])
  let split := Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) Bool
  have query : QueryImplements (fun H : Oracle n m => controlled fun i => basisMap (add (H i))) xorOracle 1 :=
    ((QueryImplements.oracle _).submatrix split split).congr fun H => selectedBy_basisMap fun i => add (H i)
  obtain ⟨B, queries, same⟩ :=
    OracleCircuitAlgorithm.exists_queryAlgorithm (O := fun H _ => xorOracle H) A G.isUnitary (fun _ => query) isState_zeros a
  refine ⟨⟨BitString m, fun _ y => basisMap (add y), fun _ => unitary, { B with output := fun z => B.output z 0 }⟩,
    queries.trans (mul_one _), funext fun H => (Law.map_eq_coin _ _).trans (congrArg coin ?_)⟩
  refine ((B.pr_law (isIsometry_controlled fun i => unitary (H i)) (· 0 = true)).trans (same H _)).trans ?_
  simp only [outputProb, oneBit_eq_iff, OracleCircuitAlgorithm.prob]

/-- Classical queries are a special case of quantum ones. -/
theorem ClassicalQueryAlgorithm.exists_quantum {X Y Out : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] (B : ClassicalQueryAlgorithm X Y Out) :
    ∃ A : QuantumQueryAlgorithm X Y Out, A.queries ≤ B.queries ∧ A.run = B.run := by
  obtain ⟨trees, depth, run⟩ := B.exists_trees
  obtain ⟨algorithm, cost, same⟩ := HasQueryAlgorithm.of_randomized (fun H : X → Y => H) depth
  let A : QuantumQueryAlgorithm X Y Out :=
    ⟨Y, fun _ y => basisMap (· + y), fun _ y => isIsometry_basisMap (add_left_injective y), algorithm⟩
  have oracle (H : X → Y) : A.oracle H = standardOracle H := by
    ext ⟨i, y⟩ ⟨j, z⟩
    by_cases h : i = j <;> simp [A, QuantumQueryAlgorithm.oracle, controlled_apply, standardOracle, basisMap_apply, h]
  refine ⟨A, cost, funext fun H => Law.ext_pr fun o => ?_⟩
  rw [run]
  exact (algorithm.pr_law (isIsometry_controlled fun i => A.gate_isUnitary i (H i)) _).trans
    ((congrArg (algorithm.prob · _) (oracle H)).trans (same H _))

/-- Two queries `|i, y⟩ ↦ |i, y + H i⟩` do the work of one in the sense of Section 5: read the value, apply the unitary that
belongs to it, and erase it. -/
theorem QuantumQueryAlgorithm.exists_standard {X Y Out : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] (A : QuantumQueryAlgorithm X Y Out) :
    ∃ B : QueryAlgorithm (X × Y) Out, B.queries = 2 * A.queries ∧ ∀ H E, B.prob (standardOracle H) E = (A.run H).pr E := by
  have query : QueryImplements (fun H : X → Y => standardOracle H) A.oracle 2 :=
    .controlled (V := fun (H : X → Y) i => A.gate i (H i)) fun i =>
      .on_value id i (V := fun _ y => A.gate i y) fun y => .const (A.gate_isUnitary i y)
  obtain ⟨B, queries, same⟩ := A.algorithm.exists_substitute query
  exact ⟨B, queries, fun H E =>
    (same H E).trans (A.algorithm.pr_law (isIsometry_controlled fun i => A.gate_isUnitary i (H i)) E).symm⟩

/-! ## A small game -/

/-- The input is a random position, and the secret is the bit at that position. -/
def lookupGame (n : ℕ) : Game n 1 n := fun H => (unif (BitString n)).map fun a => (a, H a 0)

/-- It is a classical game with one query. -/
theorem lookupGame_isClassical : (lookupGame n).IsClassical 1 :=
  ⟨(unif (BitString n)).map fun a => .ask a fun y => .ret (a, y 0), by simp [Cryptography.QueryAlg.AtMost], fun _ => rfl⟩

/-- The circuit that queries its input and outputs the answer. -/
def lookupCircuit (G : AlgebraicGates) (n : ℕ) : QuantumCircuit G n 1 n 1 := ⟨1, [.query () (.refl _)], .inr⟩

/-- That circuit always wins. -/
theorem lookupCircuit_wins : (lookupGame n).success (lookupCircuit G n).run = 1 := by
  have correct (a : BitString n) (H : Oracle n 1) : (lookupCircuit G n).run a H = .pure (H a 0) := by
    have final : (1 * onWires (.refl _) (xorOracle H)) *ᵥ inputState a zeros = ket (Sum.elim a (H a)) := by
      simp only [Matrix.one_mul, onWires_refl, inputState_zeros, xorOracle_mulVec_ket, Bool.false_xor]
    refine (congrArg (fun ψ => coin (outcomeProb ψ fun z => z ∘ Sum.inr = fun _ => true)) final).trans ?_
    rw [outcomeProb_ket]
    cases h : H a 0 <;> simp [oneBit_eq_iff, h]
  simp [Game.success, lookupGame, correct, Law.mass_pure]

/-- An algorithm that makes no query learns nothing about the oracle, and wins half the time. -/
theorem lookupGame_needs_a_query (B : BitString n → ClassicalQueryAlgorithm (BitString n) (BitString 1) Bool)
    (none : ∀ a, (B a).queries = 0) : ((lookupGame n).success fun a => (B a).run) = 1 / 2 := by
  have blind (a : BitString n) (H : Oracle n 1) : (B a).run H = (B a).output [] := by rw [ClassicalQueryAlgorithm.run, none]; rfl
  have half (a : BitString n) : ((unif (Oracle n 1)).ex fun H => ((B a).output []).mass (H a 0)) = 1 / 2 := by
    rw [unif_fun, Law.ex_pi_apply (fun _ => unif (BitString 1)) a fun y => ((B a).output []).mass (y 0), unif_fun,
      Law.ex_pi_apply (fun _ => unif Bool), ex_unif, Law.sum_mass]
    simp
  simp only [Game.success, lookupGame, Law.ex_map, blind]
  rw [Law.ex_comm]
  simp only [half, Law.ex_const]

end QuantumOracleQueries
