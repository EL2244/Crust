import QuantumOracleQueries.Background.AlgebraicGates
import QuantumOracleQueries.Background.Compiling.Programs
import QuantumOracleQueries.Fakes.GateByGate
import QuantumOracleQueries.Simulation.Estimation

/-!
# Tests of the notion of a set of gates with algebraic entries

The usual universal set is one, so the theorems apply to ordinary circuits. And no such set is more powerful than the usual
one: adding it to the standard gates does not change `PromiseBQP`.
-/

noncomputable section
namespace QuantumOracleQueries.Sanity
open Matrix Complexity Shared.Quantum

/-- **NOT, CNOT, Toffoli, Hadamard and the powers of T have algebraic entries.** -/
theorem standardGates_algebraic : ∃ G : AlgebraicGates, {g | g ∈ G.gates} = standardGates := by
  have reversible {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool) (y x) : IsAlgebraic ℚ (basisMap f y x) := by
    rw [basisMap_apply]
    split_ifs
    exacts [isAlgebraic_one, isAlgebraic_zero]
  have hadamard (y x : Fin 1 → Bool) : IsAlgebraic ℚ ((((√2)⁻¹ : ℝ) : ℂ) * oneQubit 1 1 1 (-1) y x) := by
    refine .of_pow two_pos ?_
    rw [mul_pow, sq, invSqrtTwo_mul_self, oneQubit, of_apply]
    split_ifs <;> simpa using isAlgebraic_ratCast ℚ (A := ℂ) 2⁻¹
  have phase (k : ℕ) (y x : Fin 1 → Bool) :
      IsAlgebraic ℚ (oneQubit 1 0 0 (Complex.exp ((k * Real.pi / 4 : ℝ) * Complex.I)) y x) := by
    have root := ((Complex.isIntegral_exp_rat_mul_pi_mul_I (k / 4)).tower_top (A := ℚ)).isAlgebraic
    rw [oneQubit, of_apply]
    split_ifs
    exacts [by simpa [mul_div_right_comm] using root, isAlgebraic_zero, isAlgebraic_zero, isAlgebraic_one]
  have mem (g : QGate) : g ∈ isGateSet_standardGates.finite.toFinset.toList ↔ g ∈ standardGates := by simp
  refine ⟨⟨_, fun g hg => isGateSet_standardGates.isUnitary g ((mem g).1 hg), fun g hg => ?_⟩, Set.ext mem⟩
  obtain basic | ⟨k, rfl⟩ := (mem g).1 hg
  · obtain rfl | rfl | rfl | rfl : g = .not ∨ g = .cnot ∨ g = .toffoli ∨ g = .hadamard := basic
    exacts [reversible _, reversible _, reversible _, hadamard]
  · exact phase k

/-- The standard gates can approximate the output of a polynomial-time algorithm that also has the gates `G`. -/
theorem exists_qApprox_of_algebraic (G : AlgebraicGates) {P : QProgram ℕ (List Bool) fun _ => Bool} (hP : P.IsPolyTime) :
    ∃ μ : List Bool → Law Bool, QApprox enc μ ∧ ∀ x E, (μ x).pr E = P.prob G.get x E := by
  obtain ⟨qubits, code, output⟩ := P
  obtain ⟨hqubits : PTime enc qubits, hcode : PTime enc code,
    houtput : PTime (ext enc fun _ => List Bool) fun p => output p.1 p.2⟩ := isPolyTime_iff.1 hP
  have gate : Approximable (ext enc fun _ : List Bool => (ℕ ⊕ ℕ) × List ℕ) fun p =>
      gateAt (qubits p.1) (Sum.elim numberedGate G.get p.2.1) p.2.2 := by
    have number : PTime (ext enc fun _ : List Bool => (ℕ ⊕ ℕ) × List ℕ) fun p => p.2.1.elim (fun k => k) fun k => k := by ptime
    exact (Approximable.ite (c := fun p => p.2.1.getRight? = none) (by ptime)
      (Compiles.gateAt hqubits.weaken number PTime.var.snd).approximable
      (G.approximable hqubits.weaken number PTime.var.snd)).congr fun ⟨_, name, _⟩ => by cases name <;> rfl
  have circuit : Approximable enc fun x => codeOp (Sum.elim numberedGate G.get) (qubits x) (code x) := by
    have step := gate.pull (e' := ext enc fun _ : List Bool => ℕ) (fun p => ⟨p.1, (code p.1).getD p.2 (.inl 0, [])⟩) (by ptree)
    refine (Approximable.evolve (U := fun x t => gateAt (qubits x) (Sum.elim numberedGate G.get ((code x).getD t (.inl 0, [])).1)
      ((code x).getD t (.inl 0, [])).2) step hcode.length).congr fun x => ?_
    exact (evolve_eq_of_getElem (codeOp _ _) _ rfl (fun _ _ => rfl) _ _ fun t ht => by simp [ht]).symm
  have state (x : List Bool) := (circuit.isUnitary x).isState_mulVec isState_zeros
  exact ⟨_, (circuit.qApprox (x := fun _ _ => false) (by ptime) fun x => (state x).pr_law).map
    (f := fun x z => output x (List.ofFn z)) (by ptime), fun x E => (state x).pr_law fun z => E (output x (List.ofFn z))⟩

/-- **Adding gates with algebraic entries does not change `PromiseBQP`.** On the left, a program may use the gates of `G` as it
would use oracle gates. -/
theorem inBQPWith_algebraic_iff (G : AlgebraicGates) (A : Problem) : InBQPWith G.get A ↔ A ∈ PromiseBQP := by
  constructor
  · -- A vote lowers the error to 1/4, and approximating the gates adds 1/12.
    rintro ⟨P, hP, yes, no⟩
    obtain ⟨μ, hμ, same⟩ := exists_qApprox_of_algebraic G hP
    have votes : QApprox enc fun x => Estimation.vote (μ x) 1 3 2 := (hμ.iid (.const _)).map (by ptime)
    obtain ⟨ν, hν, close⟩ := votes.exists_sample (.const 11)
    obtain ⟨P', hP', correct⟩ := qSample_iff.1 hν
    have decides (x : List Bool) := Estimation.vote_decides (μ x) 1 three_pos 2
    have error (x : List Bool) := abs_le.1 (close x (· = true))
    refine ⟨P', hP', fun x hx => ?_, fun x hx => ?_⟩ <;> rw [← correct]
    · have := (decides x).accepts (by rw [same]; push_cast; linarith [yes x hx])
      push_cast at error
      linarith [(error x).1]
    · have := (decides x).rejects (by rw [same]; push_cast; linarith [no x hx])
      push_cast at error
      linarith [(error x).2]
  · -- The new gates need not be used.
    rintro ⟨⟨qubits, code, output⟩, hP, correct⟩
    obtain ⟨hqubits : PTime enc qubits, hcode : PTime enc code,
      houtput : PTime (ext enc fun _ => List Bool) fun p => output p.1 p.2⟩ := isPolyTime_iff.1 hP
    obtain ⟨P', hqubits', hcode', houtput', same⟩ := (Compiles.codeOp (O := G.get) hqubits hcode).exists_program
      (output := fun x z => output x (List.ofFn z)) (by ptime)
    exact ⟨P', isPolyTime_iff.2 ⟨hqubits', hcode', houtput'⟩, by simp only [same]; exact correct⟩

end QuantumOracleQueries.Sanity
