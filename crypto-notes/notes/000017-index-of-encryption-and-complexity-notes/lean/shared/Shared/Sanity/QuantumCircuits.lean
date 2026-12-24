import Shared.Quantum.Circuits.Uniform
import Shared.Quantum.Circuits.Oracles
import Shared.Quantum.Circuits.Phases
import Shared.Quantum.Circuits.Control
import Shared.Complexity.Machines.Basic

/-! # Tests of quantum gates, circuits and BQP

This file tests `IsState`, `IsUnitary`, `tensorPi`, `evolve`, `onWires`, `QGate`, `IsGateSet`, `QCircuit`, `Implements`,
`QOracleCircuit`, `codeOp` and `BQP`. The gates have their usual matrices, the first gate acts first, and amplitudes interfere.
The type of gates does not ask for unitarity, an oracle gate gives no controlled access, circuits written as data are the
circuits of standard gates, and the machines that write them carry no advice. -/

noncomputable section
namespace Shared.Quantum.Sanity.QuantumCircuits
open Matrix Function Complexity Cryptography
open scoped Kronecker

/-! ## Vectors and operators -/

section Operators
variable {ι κ : Type}

/-- The vector with the amplitudes 1 and 1 is not a state, although its largest amplitude has absolute value 1. -/
theorem not_isState_ones : ¬IsState (fun _ : Bool => (1 : ℂ)) := by
  simp [IsState, normSq]

/-- Erasing a bit is not unitary. -/
theorem not_isUnitary_erase : ¬IsUnitary (basisMap fun _ : Bool => false) := fun h => by
  simpa [mul_apply, basisMap_apply] using congrFun (congrFun h true) false

/-- For two registers, `tensorPi` is the Kronecker product. -/
theorem tensorPi_two (U : Fin 2 → Op ι) (y x : Fin 2 → ι) :
    tensorPi (ι := fun _ => ι) (κ := fun _ => ι) U y x = (U 0 ⊗ₖ U 1) (y 0, y 1) (x 0, x 1) := by
  simp [tensorPi, Fin.prod_univ_two]

/-- The operator with the number 0 acts first. -/
theorem evolve_two [Fintype ι] [DecidableEq ι] (U : ℕ → Op ι) : evolve U 2 = U 1 * U 0 := by simp [evolve]

/-- An operator on the first group of qubits is its Kronecker product with the identity. -/
theorem onWires_inl_eq_kronecker [Fintype κ] (U : Op (ι → Bool)) (y x : ι ⊕ κ → Bool) :
    onWires Embedding.inl U y x = (U ⊗ₖ (1 : Op (κ → Bool))) (y ∘ .inl, y ∘ .inr) (x ∘ .inl, x ∘ .inr) := by
  by_cases h : y ∘ Sum.inr = x ∘ Sum.inr
  · rw [onWires_of_agree _ _ (by rintro (i | k) hi; exacts [(hi ⟨i, rfl⟩).elim, congrFun h k])]
    simp [h]; rfl
  · rw [onWires_of_not_agree _ _ fun agree => h (funext fun k => agree (.inr k) (by rintro ⟨_, ⟨⟩⟩))]
    simp [h]

end Operators

/-! ## Gates -/

/-- The phase gates with the angles π, π/2 and π/4 are Z, S and T. -/
theorem phase_gates : (QGate.phase Real.pi).matrix = oneQubit 1 0 0 (-1) ∧
    (QGate.phase (Real.pi / 2)).matrix = oneQubit 1 0 0 Complex.I ∧
    (QGate.phase (Real.pi / 4)).matrix = oneQubit 1 0 0 ((1 + Complex.I) / (√2 : ℝ)) := by
  refine ⟨congrArg (oneQubit 1 0 0) Complex.exp_pi_mul_I, congrArg (oneQubit 1 0 0) ?_, congrArg (oneQubit 1 0 0) ?_⟩
  · simpa using Complex.exp_pi_div_two_mul_I
  · have root : (√2 : ℝ) / 2 = 1 / √2 := by
      rw [div_eq_div_iff two_ne_zero (by positivity), Real.mul_self_sqrt zero_le_two, one_mul]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, root]
    push_cast; ring

/-- The entries of `oneQubit` are listed by rows: the image of |0⟩ is the column `a, c`. -/
theorem oneQubit_mulVec_zero (a b c d : ℂ) (y : Fin 1 → Bool) :
    (oneQubit a b c d *ᵥ zeros) y = if y 0 then c else a := by
  simp [zeros, oneQubit]

/-- Some `QGate` is not unitary. It lies in no `gatesOn k` and in no set that satisfies `IsGateSet`. -/
theorem exists_gate_not_unitary : ∃ g : QGate, ¬IsUnitary g.matrix ∧ (∀ k, g ∉ gatesOn k) ∧ ∀ G, IsGateSet G → g ∉ G := by
  have no : ¬IsUnitary (0 : Op (Fin 1 → Bool)) := fun h => by simpa using congrFun (congrFun h fun _ => false) fun _ => false
  exact ⟨⟨1, 0⟩, no, fun _ h => no h.2, fun _ hG h => no (hG.isUnitary _ h)⟩

/-- Over a set of gates that are not unitary, `prob` can take the value 4. -/
theorem gates_need_not_be_unitary :
    ∃ (G : Set QGate) (A : CircuitAlgorithm G Empty Empty), A.prob Empty.elim (fun _ => True) = 4 := by
  refine ⟨Set.univ, ⟨0, [⟨⟨0, (2 : ℂ) • 1⟩, trivial, Embedding.ofIsEmpty⟩], Embedding.ofIsEmpty⟩, ?_⟩
  simp only [CircuitAlgorithm.prob, CircuitAlgorithm.probWithAdvice, QCircuit.op_cons, QCircuit.op_nil, Matrix.one_mul,
    PlacedGate.op, onWires_smul, onWires_one, smul_mulVec, one_mulVec, outcomeProb_smul, inputState_zeros]
  rw [outcomeProb_ket]; norm_num

/-- Hadamard, T and CNOT alone are not a gate set in the sense of `IsGateSet`, which asks for the Toffoli gate itself. They
express the standard gates at a constant cost (`expresses_standardGates`). -/
theorem not_isGateSet_clifford_t : ¬IsGateSet {.hadamard, .phase (Real.pi / 4), .cnot} := fun h => by
  rcases h.contains (reversibleGates_subset toffoli_mem_reversibleGates) with e | e | e <;>
    exact absurd (congrArg QGate.arity e) (by decide)

/-! ## Circuits -/

/-- A Hadamard gate on the first of two qubits. -/
def hadamardFirst : PlacedGate toffoliHadamard (Fin 2) := ⟨.hadamard, hadamard_mem_toffoliHadamard, wire₁ 0⟩

/-- A controlled NOT from the first qubit to the second. -/
def copyFirst : PlacedGate toffoliHadamard (Fin 2) :=
  ⟨.cnot, reversibleGates_subset cnot_mem_reversibleGates, wire₂ 0 1 (by decide)⟩

/-- The action of the controlled NOT on amplitudes. -/
theorem copyFirst_mulVec (ψ : Ket (Fin 2 → Bool)) (y : Fin 2 → Bool) :
    (copyFirst.op *ᵥ ψ) y = ψ (update y 1 (xor (y 1) (y 0))) := by
  rw [show copyFirst.op = _ from onWires_cnot (wire₂ (0 : Fin 2) 1 (by decide)), basisMap_mulVec_of_involutive fun z => by simp]
  rfl

/-- Hadamard and then CNOT make the Bell state (|00⟩ + |11⟩)/√2. -/
theorem bell_circuit (y : Fin 2 → Bool) : (QCircuit.op [hadamardFirst, copyFirst] *ᵥ zeros) y =
    if y 0 = y 1 then (((√2)⁻¹ : ℝ) : ℂ) else 0 := by
  simp only [QCircuit.op_cons, QCircuit.op_nil, Matrix.one_mul, ← mulVec_mulVec]
  rw [copyFirst_mulVec, show hadamardFirst.op = hadamardOn 0 from rfl, hadamardOn_mulVec]
  cases h₀ : y 0 <;> cases h₁ : y 1 <;> simp [zeros, ket_apply, funext_iff, Fin.forall_fin_two, h₀, h₁]

/-- CNOT and then Hadamard leave the second qubit in |0⟩. So the first gate of the list acts first. -/
theorem bell_circuit_reversed (y : Fin 2 → Bool) : (QCircuit.op [copyFirst, hadamardFirst] *ᵥ zeros) y =
    if y 1 then 0 else (((√2)⁻¹ : ℝ) : ℂ) := by
  simp only [QCircuit.op_cons, QCircuit.op_nil, Matrix.one_mul, ← mulVec_mulVec]
  rw [show hadamardFirst.op = hadamardOn 0 from rfl, hadamardOn_mulVec, copyFirst_mulVec, copyFirst_mulVec]
  cases h₀ : y 0 <;> cases h₁ : y 1 <;> simp [zeros, ket_apply, funext_iff, Fin.forall_fin_two, h₀, h₁]

/-- The circuit for the Bell state has depth 2 and not depth 1. -/
theorem bell_circuit_depth : QCircuit.DepthAtMost [hadamardFirst, copyFirst] 2 ∧
    ¬QCircuit.DepthAtMost [hadamardFirst, copyFirst] 1 :=
  ⟨QCircuit.depthAtMost_length _, fun ⟨layer, h⟩ =>
    absurd (h (0 : Fin 2) (1 : Fin 2) (by decide) ⟨(0 : Fin 1), (0 : Fin 2), rfl⟩)
      (by rw [Subsingleton.elim (layer _) (layer _)]; exact lt_irrefl _)⟩

/-- Two gates that share a qubit do not fit into one layer. -/
theorem not_depth_one {G : Set QGate} {ι : Type} (g h : PlacedGate G ι) (overlap : ∃ a b, g.wires a = h.wires b) :
    ¬QCircuit.DepthAtMost [g, h] 1 := by
  rintro ⟨layer, le⟩
  exact absurd (le ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp) overlap) (by omega)

/-- To copy a bit into the ancilla leaves the bit alone, but it does not implement the identity, since the ancilla is not
returned to |0⟩. -/
theorem not_implements_copy : ¬Implements (xorOracle fun (x : Unit → Bool) (_ : Unit) => x ()) (1 : Op (Unit → Bool)) := fun h => by
  have := congrFun (h fun _ => true) fun _ => true
  rw [inputState_zeros, xorOracle_mulVec_ket] at this
  simp [zeros, ket_apply, funext_iff] at this

/-! ## Oracle gates -/

section Oracles
variable {G : Set QGate} {N ι In Out : Type} {Q : N → Type} [Fintype ι] [DecidableEq ι] [Fintype In] [DecidableEq In]

/-- A factor on the oracles appears once for each query. -/
theorem op_smul (C : QOracleCircuit G Q ι) (O : ∀ a, Op (Q a → Bool)) (c : ℂ) :
    C.op (fun a => c • O a) = c ^ C.queries • C.op O := by
  induction C with
  | nil => simp [QOracleCircuit.op]
  | cons g C ih => cases g <;> simp [QOracleCircuit.op, ih, onWires_smul, pow_succ, smul_smul, mul_comm]

/-- An oracle gate gives no controlled access: the global phase of the oracle cannot be seen. -/
theorem prob_phase (A : OracleCircuitAlgorithm G Q In Out) (O : ∀ a, Op (Q a → Bool)) {c : ℂ} (hc : ‖c‖ = 1) (x : In → Bool)
    (E : (Out → Bool) → Prop) : A.prob (fun a => c • O a) x E = A.prob O x E := by
  simp [OracleCircuitAlgorithm.prob, OracleCircuitAlgorithm.probWithAdvice, op_smul, smul_mulVec, outcomeProb_smul, hc]

/-- Without a query nothing is learned about the oracle. -/
theorem op_of_no_queries (C : QOracleCircuit G Q ι) (h : C.queries = 0) (O O' : ∀ a, Op (Q a → Bool)) : C.op O = C.op O' := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    cases g
    · simp only [QOracleCircuit.op, ih (by simpa using h)]
    · simp at h

end Oracles

/-- The oracle on qubits is the standard oracle, where the sum of two bits is their XOR. -/
theorem xorOracle_eq_standardOracle {ι κ : Type} [Fintype ι] [Fintype κ] (f : (ι → Bool) → κ → Bool) (y x : ι ⊕ κ → Bool) :
    xorOracle f y x = standardOracle f (y ∘ .inl, y ∘ .inr) (x ∘ .inl, x ∘ .inr) :=
  if_congr (by simp [funext_iff, Bool.add_eq_xor]) rfl rfl

/-! ## Circuits as data -/

/-- The numbered gates are exactly the standard gates. -/
theorem range_numberedGate : Set.range numberedGate = standardGates := by
  refine Set.Subset.antisymm (by rintro _ ⟨k, rfl⟩; exact numberedGate_mem k) ?_
  rintro g ((rfl | rfl | rfl | rfl) | ⟨k, rfl⟩)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨k + 4, rfl⟩]

/-- An instruction that names a qubit twice, a qubit that does not exist, or too few qubits, does nothing. -/
theorem gateAt_malformed : gateAt 2 .cnot [0, 0] = 1 ∧ gateAt 1 .not [1] = 1 ∧ gateAt 2 .cnot [0] = 1 := by
  have idle {n g l} (h : ¬∃ w : Fin (QGate.arity g) ↪ Fin n, l = List.ofFn fun i => (w i).val) : gateAt n g l = 1 := by
    simp only [gateAt, h, ↓reduceDIte]
  refine ⟨idle ?_, idle ?_, idle ?_⟩ <;> rintro ⟨w, h⟩
  · simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at h
    exact absurd (w.injective (Fin.ext (h.1.symm.trans h.2))) (by decide)
  · simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at h
    exact absurd (w 0).2 (by rw [← show 1 = (w 0).val from h]; decide)
  · simpa using congrArg List.length h

/-- The first instruction acts first: NOT and then CNOT take |00⟩ to |11⟩, and the other order takes it to |10⟩. -/
theorem first_gate_acts_first :
    codeOp numberedGate 2 [(0, [0]), (1, [0, 1])] *ᵥ zeros = ket ![true, true] ∧
    codeOp numberedGate 2 [(1, [0, 1]), (0, [0])] *ᵥ zeros = ket ![true, false] := by
  have not : gateAt 2 (numberedGate 0) [0] = _ := (gateAt_ofFn .not (wire₁ (0 : Fin 2))).trans (onWires_not _)
  have cnot : gateAt 2 (numberedGate 1) [0, 1] = _ :=
    (gateAt_ofFn .cnot (wire₂ (0 : Fin 2) 1 (by decide))).trans (onWires_cnot _)
  constructor <;>
  · simp only [codeOp, Matrix.one_mul, ← mulVec_mulVec, not, cnot, zeros, basisMap_mulVec_ket]
    congr 1
    decide

/-- Amplitudes interfere, and the phase counts: after H, T and H, the outcome 1 has probability sin²(π/8) = (2 − √2) / 4. -/
theorem hadamard_T_hadamard :
    outcomeProb (codeOp numberedGate 1 [(3, [0]), (5, [0]), (3, [0])] *ᵥ zeros) (· 0 = true) = (2 - √2) / 4 := by
  have gate (U : Op (Fin 1 → Bool)) : gateAt 1 ⟨1, U⟩ [0] = U :=
    (gateAt_ofFn ⟨1, U⟩ (Embedding.refl (Fin 1))).trans (onWires_refl _)
  have two : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have pos : √2 ≠ 0 := by positivity
  simp only [codeOp, numberedGate, gate, Matrix.one_mul, smul_oneQubit, oneQubit_mul, zeros, mulVec_ket, outcomeProb_eq,
    sum_oneQubit]
  simp only [oneQubit, of_apply, Nat.cast_one, one_mul, Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  simp [Complex.sq_norm, Complex.normSq_apply, -Complex.ofReal_inv, -Complex.ofReal_div]
  field_simp
  rw [show √2 ^ 4 = (√2 * √2) * (√2 * √2) by ring, two]
  linear_combination 8 * two

/-- Lists of instructions and circuits of standard gates give the same operators, with no more gates. -/
theorem codeOp_iff_circuit {n s : ℕ} (U : Op (Fin n → Bool)) :
    (∃ code, code.length ≤ s ∧ codeOp numberedGate n code = U) ↔ ∃ C : QCircuit standardGates (Fin n), C.length ≤ s ∧ C.op = U := by
  constructor
  · rintro ⟨code, short, rfl⟩
    induction code generalizing s with
    | nil => exact ⟨[], s.zero_le, rfl⟩
    | cons c code ih =>
      obtain ⟨C, hC, e⟩ := ih le_rfl
      obtain h | ⟨w, h⟩ := gateAt_cases n (numberedGate c.1) c.2
      · exact ⟨C, hC.trans (Nat.le_of_succ_le short), by rw [codeOp, h, Matrix.mul_one, e]⟩
      · exact ⟨⟨_, numberedGate_mem c.1, w⟩ :: C, (Nat.succ_le_succ hC).trans short, by rw [codeOp, h, ← e]; rfl⟩
  · rintro ⟨C, short, rfl⟩
    induction C generalizing s with
    | nil => exact ⟨[], s.zero_le, rfl⟩
    | cons g C ih =>
      obtain ⟨code, hc, e⟩ := ih le_rfl
      obtain ⟨g, mem, w⟩ := g
      obtain ⟨k, rfl⟩ := range_numberedGate.ge mem
      exact ⟨(k, List.ofFn fun i => (w i).val) :: code, (Nat.succ_le_succ hc).trans short, by
        rw [codeOp, gateAt_ofFn, e]; rfl⟩

/-! ## BQP -/

/-- The gate of a language adds the answer to its last qubit and leaves the question alone. -/
theorem languageGate_mulVec_ket (O : Lang) (k : ℕ) (x : Fin k → Bool) (b : Bool) [Decidable (List.ofFn x ∈ O)] :
    (languageGate O k).matrix *ᵥ ket (Fin.snoc x b) = ket (Fin.snoc x (xor b (decide (List.ofFn x ∈ O)))) := by
  rw [basisMap_mulVec_ket]
  simp

/-- There are countably many Turing machines. -/
private theorem countable_turingMachine : Countable TuringMachine := by
  have move : Countable Move := Injective.countable (f := Move.offset) (by rintro (_ | _ | _) (_ | _ | _) h <;> simp_all [Move.offset])
  have action (s t : ℕ) : Countable (TuringMachine.Action s t) :=
    Injective.countable (f := fun a : TuringMachine.Action s t => (a.next, a.inputMove, a.write, a.move, a.print))
      fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by cases h; rfl
  exact Injective.countable (β := Σ s t : ℕ, Fin s × (Fin s → Option Bool → (Fin t → Option Bool) → TuringMachine.Action s t))
    (f := fun M => ⟨M.states, M.tapes, M.start, M.action⟩) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

/-- Countably many functions are computed in polynomial time. -/
private theorem countable_polyTime {α : Type} [Coded α] {β : α → Type} [∀ a, Coded (β a)] : {f : ∀ a, β a | PolyTime f}.Countable := by
  have := countable_turingMachine
  choose M c h using fun f : {f : ∀ a, β a | PolyTime f} => f.2
  exact Injective.countable (f := M) fun f g e => Subtype.ext <| funext fun a =>
    enc_injective (Tree.word_injective ((h f a).unique (e ▸ h g a)))

/-- With given oracle gates, countably many languages are decided. So the machines that write the circuits carry no advice. -/
theorem countable_inBQPWith {M : Type} [Coded M] (O : M → QGate) : {L : Lang | InBQPWith O (.ofSet L)}.Countable := by
  choose P fast yes no using fun L : {L : Lang | InBQPWith O (.ofSet L)} => L.2
  have := (countable_polyTime (α := List Bool) (β := fun _ => ℕ)).to_subtype
  have := (countable_polyTime (α := List Bool) (β := fun _ => List ((ℕ ⊕ M) × List ℕ))).to_subtype
  have := (countable_polyTime (α := List Bool × List Bool) (β := fun _ => Bool)).to_subtype
  refine Injective.countable (f := fun L => ((⟨_, (fast L).qubits⟩ : {f | PolyTime f}), (⟨_, (fast L).code⟩ : {f | PolyTime f}),
    (⟨_, (fast L).output⟩ : {f | PolyTime f}))) fun L L' e => ?_
  have same : P L = P L' := by
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
    obtain ⟨q, c, o⟩ := e
    generalize P L = A, P L' = B at q c o
    cases A; cases B
    simp only [QProgram.mk.injEq]
    exact ⟨q, c, funext fun a => funext fun z => congrFun o (a, z)⟩
  have sub {L L'} (e : P L = P L') : L.1 ⊆ L'.1 := fun x hx => by_contra fun hx' => by
    linarith [yes L x hx, e ▸ no L' x hx']
  exact Subtype.ext ((sub same).antisymm (sub same.symm))

/-- For every oracle, some language is outside BQP with and without it. -/
theorem exists_notMem_BQPWith (O : Lang) : ∃ L, L ∉ BQPWith O ∧ L ∉ BQP := by
  by_contra! all
  have : (Set.univ : Set Lang).Countable :=
    ((countable_inBQPWith (languageGate O)).union (countable_inBQPWith Empty.elim)).mono fun L _ => (em _).imp_right (all L)
  obtain ⟨f, hf⟩ := @exists_surjective_nat Lang _ (Set.countable_univ_iff.1 this)
  exact cantor_surjective (f ∘ List.length) (hf.comp fun n => ⟨List.replicate n true, List.length_replicate⟩)

/-- BQP is closed under complement, since the probabilities of the two answers add up to 1. -/
theorem compl_mem_BQP {L : Lang} (h : L ∈ BQP) : Lᶜ ∈ BQP := by
  obtain ⟨⟨qubits, code, output⟩, ⟨hq, hc, ho : PolyTime fun p : List Bool × List Bool => output p.1 p.2⟩, yes, no⟩ := h
  have ho' : PolyTime fun p : List Bool × List Bool => !output p.1 p.2 := by polytime
  have prob (a : List Bool) : QProgram.prob ⟨qubits, code, fun a l => !output a l⟩ Empty.elim a (· = true) =
      1 - QProgram.prob ⟨qubits, code, output⟩ Empty.elim a (· = true) := by
    rw [← QProgram.pr_law ⟨qubits, code, output⟩ _ (fun m => m.elim), ← Law.pr_not, QProgram.pr_law]
    simp [QProgram.prob]
  refine ⟨⟨qubits, code, fun a l => !output a l⟩, ⟨hq, hc, ho'⟩, fun a ha => ?_, fun a ha => ?_⟩ <;> rw [prob]
  · linarith [no a ha]
  · linarith [yes a (not_not.1 ha)]

end Shared.Quantum.Sanity.QuantumCircuits
