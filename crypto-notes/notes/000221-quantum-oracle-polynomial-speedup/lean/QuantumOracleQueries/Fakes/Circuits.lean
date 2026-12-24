import QuantumOracleQueries.Background.AlgebraicGates
import QuantumOracleQueries.Fakes.Preparing
import Shared.Quantum.Circuits.Oracles

/-!
# A circuit can be run on fakes, given its description

Every description, even a malformed one, stands for an attack, and one algorithm runs all these attacks on fakes. The description
of a circuit stands for an attack with the same output and the same number of queries, or one if it has none.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Function Complexity Shared.Quantum

/-! ## Reading a description -/

theorem AlgebraicGates.isUnitary_get (G : AlgebraicGates) (j : ℕ) : IsUnitary (G.get j).matrix := by
  by_cases h : j < G.gates.length
  · exact G.isUnitary _ (by simp [get, h])
  · exact invertibleGates_reversibleGates.unitary _ (by simpa [get, h] using not_mem_reversibleGates)

namespace Description
variable (G : AlgebraicGates) (D : Description) (a : List Bool)

/-- Entry number `t` in the list of gates. -/
def entry (t : ℕ) : Option ℕ × List ℕ := D.gates.getD t (none, [])

/-- The steps that a description prescribes, on the input `a`. -/
def steps : Steps (D.inputs + D.ancillas) where
  start i := a.getD i.val false
  length := D.gates.length
  isQuery t := (D.entry t).1 = none
  source t := (D.entry t).2.take D.n
  target t := (D.entry t).2.drop D.n
  gate t := gateAt _ (G.get ((D.entry t).1.getD 0)) (D.entry t).2
  gate_isUnitary _ := isUnitary_gateAt (G.isUnitary_get _) _ _

/-- The attack that a description stands for. -/
def attack : Attack (BitString D.n) (BitString D.m) (List Bool) :=
  ((D.steps G a).attack D.n D.m).map fun z => D.outputs.map (z.getD · false)

/-- **One algorithm runs all circuits over `G` on fakes.** -/
theorem fakeable (Parameters : Type) [Coded Parameters] :
    Fakeable fun p : Description × List Bool × Parameters => p.1.attack G p.2.1 := by
  have hn : PTime enc fun p : Description × List Bool × Parameters => p.1.n := by polytime
  have hq : PTime enc fun p : Description × List Bool × Parameters => p.1.inputs + p.1.ancillas := by polytime
  have entry : PTime (ext enc fun _ : Description × List Bool × Parameters => ℕ) fun p => p.1.1.entry p.2 := by polytime
  have efficient : Steps.AreEfficient enc fun p : Description × List Bool × Parameters => p.1.steps G p.2.1 := by
    refine ⟨hq, ?_, ?_, ?_, ?_, ?_, G.approximable hq.weaken (by ptime) (by ptime)⟩ <;> dsimp only [steps] <;> polytime
  exact (efficient.fakeable (m := fun p => p.1.m) hn (by polytime)).map (f := fun p z => p.1.outputs.map (z.getD · false))
    (by polytime)

/-- The attack that outputs only the first bit. -/
def guess : Attack (BitString D.n) (BitString D.m) Bool := (D.attack G a).map (·.getD 0 false)

theorem fakeable_guess (Parameters : Type) [Coded Parameters] :
    Fakeable fun p : Description × List Bool × Parameters => p.1.guess G p.2.1 :=
  (fakeable G Parameters).map (by ptime)

end Description

/-! ## The description of a circuit -/

namespace QuantumCircuit
variable {G : AlgebraicGates} {n m S ℓ : ℕ} (A : QuantumCircuit G n m S ℓ) (a : BitString S) (H : Oracle n m)

/-- The circuit on the input `a`, as an attack. -/
def attack : Attack (BitString n) (BitString m) (List Bool) := A.describe.attack G (List.ofFn a)

open Classical in
/-- How one gate is written down. -/
def written : QOracleGate {g | g ∈ G.gates} (fun _ : Unit => Fin n ⊕ Fin m) (Fin S ⊕ Fin A.ancillas) → Option ℕ × List ℕ
  | .gate g => (some (G.gates.idxOf g.gate), List.ofFn fun i => (finSumFinEquiv (g.wires i)).val)
  | .query _ wires => (none, List.ofFn fun i => (finSumFinEquiv (wires (finSumFinEquiv.symm i))).val)

theorem gates_describe : A.describe.gates = A.circuit.map A.written :=
  List.map_congr_left fun c _ => by cases c <;> rfl

/-- The attack has the queries of the circuit, or one if there is none. -/
theorem queries_attack : (A.attack a).queries = max 1 A.queries := by
  have entries : (List.range A.describe.gates.length).map A.describe.entry = A.describe.gates :=
    List.ext_getElem (by simp) fun t _ ht => by simp [Description.entry, ht]
  refine congrArg (max 1) ?_
  calc _ = ((List.range A.describe.gates.length).map A.describe.entry).countP (·.1 = none) := by
        rw [List.countP_map, List.countP_eq_length_filter]; rfl
    _ = A.queries := by
        rw [entries, gates_describe, List.countP_map]
        exact List.countP_congr fun c _ => by cases c <;> simp [written]

/-- The steps of the description apply the circuit, with its qubits renamed. -/
theorem evolve_steps : evolve ((A.describe.steps G (List.ofFn a)).step H) A.circuit.length =
    onWires (finSumFinEquiv (m := S) (n := A.ancillas)).toEmbedding (A.circuit.op fun _ => xorOracle H) := by
  let F (l : QOracleCircuit {g | g ∈ G.gates} (fun _ : Unit => Fin n ⊕ Fin m) (Fin S ⊕ Fin A.ancillas)) :=
    onWires finSumFinEquiv.toEmbedding (l.op fun _ => xorOracle H)
  refine evolve_eq_of_getElem F (F [·]) (onWires_one _)
    (fun c l => (congrArg _ (QOracleCircuit.op_append _ [c] l)).trans (onWires_mul ..)) _ _ fun t ht => ?_
  have entry : A.describe.entry t = A.written A.circuit[t] := by simp [Description.entry, gates_describe, ht]
  change (if decide ((A.describe.entry t).1 = none) then
    basisMap (answer H ((A.describe.entry t).2.take n) ((A.describe.entry t).2.drop n))
    else gateAt (S + A.ancillas) (G.get ((A.describe.entry t).1.getD 0)) (A.describe.entry t).2) = _
  rw [entry]
  rcases A.circuit[t] with g | ⟨_, w⟩
  · classical
    have same : G.get (G.gates.idxOf g.gate) = g.gate := by
      simp [AlgebraicGates.get, List.idxOf_lt_length_of_mem (show g.gate ∈ G.gates from g.mem)]
    simp only [written, reduceCtorEq, decide_false, Bool.false_eq_true, ite_false, Option.getD_some, same, F, QOracleCircuit.op,
      Matrix.one_mul, PlacedGate.op, onWires_onWires]
    exact gateAt_ofFn g.gate (g.wires.trans finSumFinEquiv.toEmbedding)
  · have left (i : Fin n) : finSumFinEquiv.symm (Fin.castLE (n.le_add_right m) i) = .inl i :=
      finSumFinEquiv.symm_apply_apply (.inl i)
    simpa [written, F, QOracleCircuit.op, onWires_onWires, List.ofFn_add, left] using
      basisMap_answer H (w.trans finSumFinEquiv.toEmbedding)

/-- The attack has the output of the circuit. -/
theorem pr_attack (E : List Bool → Prop) :
    ((A.attack a).run H).pr E = A.prob (fun _ => xorOracle H) a fun K => E (List.ofFn K) := by
  let rename : BitString (S + A.ancillas) ≃ (Fin S ⊕ Fin A.ancillas → Bool) :=
    ⟨(· ∘ finSumFinEquiv), (· ∘ finSumFinEquiv.symm), fun _ => by ext; simp, fun _ => by ext; simp⟩
  have start : rename (fun i => (List.ofFn a).getD i.val false) = Sum.elim a fun _ => false := by
    ext i
    cases i <;> simp [rename]
  have state : (A.describe.steps G (List.ofFn a)).state H A.describe.gates.length =
      (A.circuit.op (fun _ => xorOracle H) *ᵥ inputState a zeros) ∘ rename := by
    rw [Steps.state, gates_describe, List.length_map, evolve_steps, inputState_zeros, ← start, mulVec_ket]
    exact (mulVec_ket (ι := BitString (S + A.ancillas)) _ _).trans (funext fun y => onWires_equiv_apply ..)
  refine (Steps.pr_measure ..).trans ((congrArg (outcomeProb · _) state).trans (Eq.trans ?_ (outcomeProb_comp_equiv _ _ rename)))
  refine outcomeProb_congr _ fun (z : BitString (S + A.ancillas)) _ => iff_of_eq (congrArg E ?_)
  simp [describe, rename, List.map_ofFn, comp_def]

/-- A circuit with one output bit guesses the first bit of the attack's output. -/
theorem run_eq (A : QuantumCircuit G n m S 1) : A.run a = (A.describe.guess G (List.ofFn a)).run := by
  refine funext fun H => Eq.trans ?_ (Law.map_eq_coin ((A.attack a).run H) _).symm
  rw [pr_attack, run, outputProb]
  simp [oneBit_eq_iff]

end QuantumCircuit
end QuantumOracleQueries
