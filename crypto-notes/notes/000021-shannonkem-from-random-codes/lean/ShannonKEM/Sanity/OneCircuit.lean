import ShannonKEM.Sanity
import ShannonKEM.Statements.Quantum
/-!
# Tests of the quantum theorems

The formula for key search gives the published figures. A complete break needs `γ' > 1`. One-circuit
attackers include the classical ones, so they too can win the game.
-/
noncomputable section
namespace ShannonKEM.KEM.Sanity
open Shared.Quantum QuantumLevel
set_option exponentiation.threshold 600

/-- Key search succeeds with 2^143 classical gates, with 2^157 / D gates at depth `D = 2^40`, and with 2^83
gates at depth 2^96. With 2^77 gates at depth 2^40 it succeeds with probability 2^-40. -/
theorem key_search_figures :
    quantumLevel1.keySearch (2 ^ 143) 0 0 = 1 ∧ quantumLevel1.keySearch 0 (2 ^ 117) (2 ^ 40) = 1 ∧
    quantumLevel1.keySearch 0 (2 ^ 83) (2 ^ 96) = 1 ∧
    quantumLevel1.keySearch 0 (2 ^ 77) (2 ^ 40) = 1 / 2 ^ 40 := by
  norm_num [keySearch, quantumLevel1]

/-- An advantage above 1/2 takes the resources of key search. -/
theorem complete_break {L : QuantumLevel} {most margin S : ℕ} (h : L.ResistsGeneralAttackers most margin)
    (X : L.params.Implementation) (few : S ≤ most) (E : L.Attacker S) (hard : L.Assumption margin (D' E))
    (wins : 1 / 2 < X.advantage E.accepts) : 1 < γ' E := by
  by_contra small
  have := h X S few E 0 hard (by simpa using small)
  exact not_le.2 wins (this.trans (min_le_left _ _))

/-- The NOT gate. -/
def notGate : Gate Unit where
  arity := 1
  arity_le := by decide
  qubits := ⟨fun _ => (), fun a b _ => Subsingleton.elim a b⟩
  matrix := .of fun z x => if x = z + 1 then 1 else 0
  unitary := by
    have same : ∀ x y z : Bits (Fin 1), x = z + 1 ↔ z = x + 1 := by decide
    ext x y
    simp [Matrix.mul_apply, Matrix.one_apply, same x x, same y y, apply_ite, eq_comm]

theorem notGate_apply (ψ : Ket (Bits Unit)) (z) : notGate.apply ψ z = ψ (z + 1) := by
  rw [Gate.apply, Finset.sum_eq_single (z ∘ notGate.qubits + 1)]
  · refine (congrArg (· * _) (ite_eq_left rfl)).trans ((one_mul _).trans (congrArg ψ (funext fun () => ?_)))
    exact notGate.qubits.injective.extend_apply _ z (0 : Fin 1)
  · exact fun x _ h => mul_eq_zero_of_left (ite_eq_right h) _
  · simp

/-- Copying a wire to a qubit and measuring it gives the value back. -/
theorem copy_and_measure {I : QuantumInterface} {W : Type} (O : I.Oracles) (output : Unit → W)
    (s : State W) :
    mean O (fun s => if s.wires ∘ output = fun _ => 1 then 1 else 0)
      [.gates [([output ()], notGate)] (List.pairwise_singleton _ _),
        .measure 1 (fun _ => ()) fun _ => output ()] s zeroState =
      if s.wires (output ()) = 1 then 1 else 0 := by
  have written (y : Bits (Fin 1)) : (s.write (fun _ : Fin 1 => output ()) y).wires (output ()) = y 0 :=
    Function.Injective.extend_apply (f := fun _ : Fin 1 => output ())
      (fun _ _ _ => Subsingleton.elim _ _) y _ 0
  have strings : (Finset.univ : Finset (Bits (Fin 1))) = {0, 1} := by decide
  have qubit : (Finset.univ : Finset (Bits Unit)) = {0, 1} := by decide
  have apart : (0 : Bits (Fin 1)) ≠ 1 := by decide
  have apart' : (0 : Bits Unit) ≠ 1 := by decide
  have twice : (1 + 1 : Bit) = 0 := by decide
  by_cases h : s.wires (output ()) = 1 <;>
    simp [mean, h, written, strings, qubit, apart, apart', normSq, collapse, zeroState,
      notGate_apply, twice, funext_iff]

/-- A classical attacker becomes a one-circuit attacker by copying her output bit to a qubit. -/
theorem classical_attackers_are_one_circuit (L : QuantumLevel) (S : ℕ)
    (E : ClassicalProgram (L.params.attackerQueries hashGates L.d) (L.params.Challenge S) Unit) :
    ∃ E' : L.Attacker S, E'.IsOneCircuit ∧ E'.classicalCost = E.cost + 3 ∧ E'.gates = 2 ∧
      E'.accepts = E.accepts := by
  obtain ⟨Wire, steps, output⟩ := E
  let copy : Instruction L.queries (L.params.Challenge S ⊕ Wire) Unit :=
    .gates [([output ()], notGate)] (List.pairwise_singleton _ _)
  let read : Instruction L.queries (L.params.Challenge S ⊕ Wire) Unit :=
    .measure 1 (fun _ => ()) fun _ => output ()
  have run (O : L.queries.Oracles) (f s rest) :
      mean (Q := Unit) O f (steps.map (Instruction.classical (I := L.queries)) ++ rest) s zeroState =
        mean O f rest (steps.foldl (Step.run O) s) zeroState := by
    induction steps generalizing s with
    | nil => rfl
    | cons step steps ih => exact ih _
  refine ⟨⟨Wire, Unit, steps.map (Instruction.classical (I := L.queries)) ++ [copy] ++ [read], output⟩,
    ⟨steps, [copy], (), by simp [copy, Instruction.Reversible], rfl⟩, ?_, ?_, ?_⟩
  · simp only [QuantumProgram.classicalCost, List.map_append, List.sum_append, List.map_map]
    rfl
  · simp [QuantumProgram.gates, copy, read, Instruction.gateCount, Function.comp_def]
  funext O x
  simp only [QuantumProgram.accepts, QuantumProgram.prob, List.append_assoc, run,
    ClassicalProgram.accepts, ClassicalProgram.run, Function.comp_apply]
  refine Eq.trans ?_ (copy_and_measure O output _)
  exact congrArg (mean O · _ _ _) (funext fun _ => by congr)

/-- One-circuit attackers can win the game. -/
theorem one_circuit_game_can_be_won : ∀ L ∈ [quantumLevel1, quantumLevel3, quantumLevel5],
    ∀ X : L.params.Implementation, ∃ E : L.Attacker 1, E.IsOneCircuit ∧ 99 / 100 ≤ X.advantage E.accepts := by
  intro L level X
  obtain ⟨E, wins⟩ := game_can_be_won L.params (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at level ⊢
    rcases level with rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]) X hashGates L.d
  obtain ⟨E', one, -, -, same⟩ := classical_attackers_are_one_circuit L 1 E
  exact ⟨E', one, same ▸ wins⟩

end ShannonKEM.KEM.Sanity
