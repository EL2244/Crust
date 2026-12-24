import QuantumOracleQueries.Sanity.Circuits
import QuantumOracleQueries.Sanity.Gates
import QuantumOracleQueries.Simulation.AllInputs

/-!
# A circuit queries in superposition, and the new attacker does not

Deutsch's problem tells the two kinds of query apart. The oracle holds two bits, and the secret is their parity. One quantum query
finds it with certainty, while one classical query is no better than guessing.
-/

noncomputable section
namespace QuantumOracleQueries.Deutsch
open Matrix Function Shared.Quantum

/-- The parity of the two bits of the oracle. -/
def parity (H : Oracle 1 1) : Bool := xor (H (fun _ => false) 0) (H (fun _ => true) 0)

/-- The input is empty, and the secret is the parity. -/
def parityGame : Game 1 1 0 := fun H => .pure (Fin.elim0, parity H)

/-! ## One quantum query -/

/-- The qubits of a circuit with no input and two ancillas. Ancilla 0 holds the position, and ancilla 1 the answer. -/
abbrev Qubit : Type := Fin 0 ⊕ Fin 2

/-- The qubits of the query gate. -/
def queryWires : Fin 1 ⊕ Fin 1 ↪ Qubit := ⟨Sum.elim (fun _ => .inr 0) fun _ => .inr 1, by decide⟩

variable {G : AlgebraicGates} (hG : toffoliHadamard ⊆ {g | g ∈ G.gates})

/-- Deutsch's gates query the state `|+⟩|−⟩`, and then apply a Hadamard gate to the position. -/
def gates : QOracleCircuit {g | g ∈ G.gates} (fun _ : Unit => Fin 1 ⊕ Fin 1) Qubit :=
  let not (j : Fin 2) := .gate ⟨.not, hG (reversibleGates_subset not_mem_reversibleGates), wire₁ (.inr j)⟩
  let hadamard (j : Fin 2) := .gate ⟨.hadamard, hG hadamard_mem_toffoliHadamard, wire₁ (.inr j)⟩
  [not 1, hadamard 1, hadamard 0, .query () queryWires, hadamard 0]

/-- The circuit applies these gates and outputs the position. -/
abbrev circuit : QuantumCircuit G 1 1 0 1 := ⟨2, gates hG, wire₁ (.inr 0)⟩

/-- The state `∑ f i y · |i, y⟩`. The next five lemmas follow it through the circuit. -/
def amplitudes (f : Bool → Bool → ℂ) : Ket (Qubit → Bool) := fun z => f (z (.inr 0)) (z (.inr 1))

theorem inputState_eq (a : BitString 0) : inputState a zeros = amplitudes fun i y => if i = false ∧ y = false then 1 else 0 := by
  ext z
  simp [inputState, zeros, ket_def, amplitudes, funext_iff, Fin.forall_fin_two]

variable (f : Bool → Bool → ℂ)

theorem not_answer : onWires (wire₁ (.inr 1)) QGate.not.matrix *ᵥ amplitudes f = amplitudes fun i y => f i (!y) := by
  rw [onWires_not, basisMap_mulVec_of_involutive fun z => by simp]
  rfl

theorem hadamard_answer : onWires (wire₁ (.inr 1)) QGate.hadamard.matrix *ᵥ amplitudes f =
    amplitudes fun i y => ((√2)⁻¹ : ℝ) * (f i false + (if y then -1 else 1) * f i true) :=
  funext (hadamardOn_mulVec _ _)

theorem hadamard_position : onWires (wire₁ (.inr 0)) QGate.hadamard.matrix *ᵥ amplitudes f =
    amplitudes fun i y => ((√2)⁻¹ : ℝ) * (f false y + (if i then -1 else 1) * f true y) :=
  funext (hadamardOn_mulVec _ _)

theorem query (H : Oracle 1 1) :
    onWires queryWires (xorOracle H) *ᵥ amplitudes f = amplitudes fun i y => f i (xor y (H (fun _ => i) 0)) := by
  ext z
  rw [onWires_mulVec, xorOracle, basisMap_mulVec_of_involutive fun v => by ext (_ | _) <;> simp]
  exact congrArg₂ f (overwrite_apply queryWires _ z (.inl 0)) (overwrite_apply queryWires _ z (.inr 0))

/-- The two paths that lead to the wrong guess cancel. -/
theorem wrong_guess_cancels (a : BitString 0) (H : Oracle 1 1) (z : Qubit → Bool) (wrong : z (.inr 0) = !parity H) :
    ((gates hG).op (fun _ => xorOracle H) *ᵥ inputState a zeros) z = 0 := by
  simp only [gates, QOracleCircuit.op, PlacedGate.op, Matrix.one_mul, ← mulVec_mulVec]
  rw [inputState_eq, not_answer, hadamard_answer, hadamard_position, query, hadamard_position, amplitudes, wrong, parity]
  cases z (.inr 1) <;> cases H (fun _ => false) 0 <;> cases H (fun _ => true) 0 <;> simp

theorem circuit_never_errs (a : BitString 0) (H : Oracle 1 1) : ((circuit hG).outputProb a H fun _ => !parity H) = 0 := by
  rw [QuantumCircuit.outputProb, OracleCircuitAlgorithm.prob, OracleCircuitAlgorithm.probWithAdvice,
    outcomeProb_congr (F := fun _ => False), outcomeProb_false]
  exact fun z nonzero => iff_false_intro fun wrong => nonzero (wrong_guess_cancels hG a H z (congrFun wrong 0))

/-- **A circuit of standard gates with one quantum query always wins.** -/
theorem one_quantum_query_wins : ∃ (G : AlgebraicGates) (A : QuantumCircuit G 1 1 0 1),
    {g | g ∈ G.gates} = standardGates ∧ A.queries = 1 ∧ parityGame.success A.run = 1 := by
  obtain ⟨G, standard⟩ := Sanity.standardGates_algebraic
  have hG : toffoliHadamard ⊆ {g | g ∈ G.gates} := standard ▸ toffoliHadamard_subset_standardGates
  have right (a : BitString 0) (H : Oracle 1 1) : ((circuit hG).run a H).mass (parity H) = 1 := by
    have wrong := ((circuit hG).mass_run a H _).trans (circuit_never_errs hG a H)
    rw [← ((circuit hG).run a H).sum_mass, Fintype.sum_bool]
    revert wrong
    cases parity H <;> simp +contextual
  exact ⟨G, circuit hG, standard, rfl, by simp [Game.success, parityGame, right]⟩

/-! ## One classical query -/

/-- The value at one position says nothing about the parity. -/
theorem one_value_is_useless (i : BitString 1) (guess : BitString 1 → Law Bool) :
    ((unif (Oracle 1 1)).ex fun H => (guess (H i)).mass (parity H)) = 1 / 2 := by
  have independent : Bijective fun H : Oracle 1 1 => (H i, parity H) := by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun (y, c) => ?_, by simp⟩
    refine ⟨fun j => if j 0 = i 0 then y else fun _ => xor c (y 0), Prod.ext (ite_eq_left rfl) ?_⟩
    cases i 0 <;> cases c <;> simp [parity]
  rw [ex_unif, independent.sum_comp fun p => (guess p.1).mass p.2, Fintype.sum_prod_type]
  simp only [Law.sum_mass]
  norm_num

/-- **An algorithm with at most one classical query wins half the time.** -/
theorem one_classical_query_fails (B : ClassicalQueryAlgorithm (BitString 1) (BitString 1) Bool) (few : B.queries ≤ 1) :
    (parityGame.success fun _ => B.run) = 1 / 2 := by
  change ((unif (Oracle 1 1)).ex fun H => (B.view H B.queries).ex fun ρ => (B.output ρ).mass (parity H)) = 1 / 2
  obtain none | one : B.queries = 0 ∨ B.queries = 1 := by omega
  · rw [none]
    exact one_value_is_useless default fun _ => B.output []
  · rw [one]
    calc _ = (B.next []).ex fun i => (unif (Oracle 1 1)).ex fun H => (B.output [(i, H i)]).mass (parity H) :=
          Law.ex_comm (unif (Oracle 1 1)) (B.next []) _
      _ = 1 / 2 := (Law.ex_congr _ fun i => one_value_is_useless i fun y => B.output [(i, y)]).trans (Law.ex_const _ _)

/-- So one classical query does not simulate Deutsch's circuit. -/
theorem one_classical_query_does_not_simulate : ∃ (G : AlgebraicGates) (A : QuantumCircuit G 1 1 0 1), A.queries = 1 ∧
    ∀ (B : ClassicalQueryAlgorithm (BitString 1) (BitString 1) Bool) (ε γ : ℝ), B.queries ≤ 1 → 0 ≤ ε →
      Simulates ε γ (fun _ => B.run) A.run → 1 / 2 ≤ ε + γ := by
  obtain ⟨G, A, -, queries, wins⟩ := one_quantum_query_wins
  refine ⟨G, A, queries, fun B ε γ few hε simulates => ?_⟩
  have close := simulation_matches_success _ _ _ parityGame _ _ ε γ hε simulates
  rw [wins, one_classical_query_fails B few] at close
  exact close.trans' (by norm_num)

end QuantumOracleQueries.Deutsch
