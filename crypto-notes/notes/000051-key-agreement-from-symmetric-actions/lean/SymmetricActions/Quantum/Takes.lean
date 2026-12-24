import SymmetricActions.Quantum.Push

/-! # Circuits that take one state to another

The algorithm is described by following its ideal states. One circuit has to serve for a whole family of inputs, and does
not know which of them it is given. The paper counts steps and errors separately. Here every gate is allowed an error of
`2 ^ (-p)`, so there is only one number to follow. Qubits on which no gate acts are free. -/

noncomputable section
namespace SymmetricActions.Quantum
open Matrix Function Complexity Shared.Quantum

variable {I J X Y Z ι κ : Type} [Bits X] [Bits Y] [Bits Z] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- How far the circuit `C` is from turning `ψ` on the qubits `w` into `φ` on the qubits `w'`. -/
def deviation (C : QCircuit toffoliHadamard ι) (w : Idx X ↪ ι) (w' : Idx Y ↪ ι) (ψ : Ket X) (φ : Ket Y) : ℝ :=
  ‖C.op *ᵥ placeKet w ψ - placeKet w' φ‖₂

/-- One circuit of `s` NOT, CNOT, Toffoli and Hadamard gates takes each state `ψ i` to within `s / 2 ^ p` of `φ i`. All
its other qubits start and end blank. -/
def Takes (p s : ℕ) (ψ : I → Ket X) (φ : I → Ket Y) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (C : QCircuit toffoliHadamard ι) (w : Idx X ↪ ι) (w' : Idx Y ↪ ι),
    C.length ≤ s ∧ ∀ i, deviation C w w' (ψ i) (φ i) ≤ s / 2 ^ p

variable {p s t : ℕ} {ψ : I → Ket X} {φ : I → Ket Y} {χ : I → Ket Z}

theorem isUnitary_op (C : QCircuit toffoliHadamard ι) : IsUnitary C.op :=
  C.isUnitary_op invertibleGates_toffoliHadamard.unitary

theorem Takes.mono (h : Takes p s ψ φ) (le : s ≤ t) : Takes p t ψ φ := by
  obtain ⟨ι, _, _, C, w, w', size, h⟩ := h
  exact ⟨ι, _, _, C, w, w', size.trans le, fun i => (h i).trans (by gcongr)⟩

theorem Takes.comp (h : Takes p s ψ φ) (f : J → I) : Takes p s (fun j => ψ (f j)) fun j => φ (f j) :=
  let ⟨ι, _, _, C, w, w', size, h⟩ := h
  ⟨ι, _, _, C, w, w', size, fun j => h (f j)⟩

theorem Takes.congr {ψ' : I → Ket X} {φ' : I → Ket Y} (h : Takes p s ψ φ) (hψ : ∀ i, ψ i = ψ' i) (hφ : ∀ i, φ i = φ' i) :
    Takes p s ψ' φ' := by rwa [← funext hψ, ← funext hφ]

/-- Running the circuit backwards. -/
theorem Takes.symm (h : Takes p s ψ φ) : Takes p s φ ψ := by
  obtain ⟨ι, _, _, C, w, w', size, h⟩ := h
  refine ⟨ι, ‹_›, ‹_›, C.inv invertibleGates_toffoliHadamard, w', w, by simpa using size, fun i => le_of_eq_of_le ?_ (h i)⟩
  rw [deviation, ← (isUnitary_op C).norm₂_mulVec, QCircuit.op_inv, mulVec_sub, mulVec_mulVec,
    (isUnitary_op C).mul_conjTranspose, one_mulVec, norm₂_sub_comm, deviation]

variable [Faithful X] [Faithful Y] [Faithful Z] [Fintype X] [Fintype Y] [Fintype Z]

theorem deviation_relabel (C : QCircuit toffoliHadamard κ) (w : Idx X ↪ κ) (w' : Idx Y ↪ κ) (u : κ ↪ ι) (ψ : Ket X)
    (φ : Ket Y) : deviation (C.relabel u) (w.trans u) (w'.trans u) ψ φ = deviation C w w' ψ φ := by
  rw [deviation, QCircuit.op_relabel, onWires_placeKet, placeKet_trans, norm₂_push_sub (pad_injective u), deviation]

/-- Sizes and errors add up. The input qubits of the second circuit are joined to the output qubits of the first. -/
theorem Takes.trans (h : Takes p s ψ φ) (h' : Takes p t φ χ) : Takes p (s + t) ψ χ := by
  obtain ⟨ι, _, _, C, w, w', size, h⟩ := h
  obtain ⟨κ, _, _, D, v, v', size', h'⟩ := h'
  obtain ⟨u, joined⟩ := Shared.Quantum.exists_glue w' v
  refine ⟨ι ⊕ κ, inferInstance, inferInstance, C.relabel .inl ++ D.relabel u, w.trans .inl, v'.trans u,
    by simpa using Nat.add_le_add size size', fun i => ?_⟩
  have first := (deviation_relabel C w w' (.inl : ι ↪ ι ⊕ κ) _ _).trans_le (h i)
  have second := (deviation_relabel D v v' u _ _).trans_le (h' i)
  rw [deviation, ← (isUnitary_op (D.relabel u)).norm₂_mulVec, mulVec_sub, ← joined] at first
  rw [deviation, QCircuit.op_append, ← mulVec_mulVec, Nat.cast_add, add_div]
  exact (norm₂_triangle ..).trans (add_le_add first second)

/-- A state may be replaced by one that is close to it. -/
theorem Takes.of_close {φ : I → Ket X} (h : ∀ i, normSq (ψ i - φ i) ≤ (1 / 2 ^ p) ^ 2) : Takes p 1 ψ φ := by
  classical
  refine ⟨Idx X, inferInstance, inferInstance, [], .refl _, .refl _, by simp, fun i => ?_⟩
  rw [deviation, QCircuit.op_nil, one_mulVec, placeKet, norm₂_push_sub (pad_toBools_injective _), Nat.cast_one]
  exact (norm₂_le_sqrt (h i)).trans_eq (Real.sqrt_sq (by positivity))

/-- An operator that has a circuit with clean ancillas. -/
theorem Takes.of_implementable {U : Op (ι → Bool)} {a d : ℕ} (hU : Implementable toffoliHadamard U s a d) (w : Idx X ↪ ι)
    (w' : Idx Y ↪ ι) (h : ∀ i, U *ᵥ placeKet w (ψ i) = placeKet w' (φ i)) : Takes p s ψ φ := by
  obtain ⟨C, size, -, hC⟩ := hU
  have blank (v : Ket (ι → Bool)) : sideBySide v (zeros : Ket (Fin a → Bool)) = push (pad .inl) v :=
    eq_push (pad_injective _) (fun y => by simp [pad_inl, sideBySide, zeros]) fun z hz =>
      mul_eq_zero_of_right _ (ket_of_ne fun e => hz (z ∘ Sum.inl) (by rw [pad_inl, ← e, Sum.elim_comp_inl_inr]))
  refine ⟨_, inferInstance, inferInstance, C, w.trans .inl, w'.trans .inl, size, fun i => ?_⟩
  rw [deviation, placeKet_trans, placeKet_trans, ← blank, ← blank, hC.mulVec_eq, h, sub_self, norm₂_zero]
  positivity

/-- The case of an operator that permutes the basis vectors. -/
theorem Takes.of_basisMap {g : (ι → Bool) → ι → Bool} {a d : ℕ} (hU : Implementable toffoliHadamard (basisMap g) s a d)
    (w : Idx X ↪ ι) (w' : Idx Y ↪ ι) {f : X → Y} (hf : Injective f)
    (h : ∀ x, g (pad w (toBools x)) = pad w' (toBools (f x))) : Takes p s ψ fun i => push f (ψ i) := by
  classical
  refine .of_implementable hU w w' fun i => ?_
  simp only [placeKet, push_eq_basisMap (pad_toBools_injective _), push_eq_basisMap hf, mulVec_mulVec, basisMap_mul_basisMap]
  exact congrArg (basisMap · *ᵥ ψ i) (funext h)

/-- Renaming the qubits is free. -/
theorem Takes.rename {e : X ≃ Y} (wiring : IsWiring e) : Takes p 0 ψ fun i => push e (ψ i) := by
  classical
  obtain ⟨w, h⟩ := wiring.isPadding
  exact .of_basisMap (g := id) (a := 0) (d := 0) (Implementable.one.congr basisMap_id.symm) w (.refl _) e.injective
    fun x => (h x).trans (pad_refl _).symm

/-- A Boolean circuit writes its value into new qubits. -/
theorem Takes.graph {f : X → Y} (h : HasCirc f s) : Takes p (8 * s + len Y) ψ fun i => push (fun x => (x, f x)) (ψ i) := by
  classical
  obtain ⟨F, hF, value⟩ := exists_circuit_on_bools h
  rw [← card_idx]
  refine .of_basisMap (implementable_xorOracle subset_rfl hF) .inl (.refl (Idx X ⊕ Idx Y))
    (fun _ _ e => congrArg Prod.fst e) fun x => Eq.trans ?_ (pad_refl _).symm
  rw [pad_inl]
  ext (j | j)
  · rfl
  · exact (Bool.false_xor _).trans (congrFun (value x) j)

/-- A Hadamard gate on each qubit. -/
theorem Takes.hadamard (ψ : I → Ket (ι → Bool)) : Takes p (Fintype.card ι) ψ fun i => hadamardTransform ι *ᵥ ψ i := by
  let w := (positions ι).toEmbedding
  have same : pad w ∘ toBools = id := funext pad_positions
  exact .of_implementable (implementable_hadamardTransform subset_rfl) w w fun i => by simp only [placeKet, same, push_id]

/-! ## Running a circuit on a superposition of its inputs -/

/-- The state `∑ V z ⊗ |z⟩`. -/
def joint (V : Z → Ket (ι → Bool)) : Ket (ι ⊕ Idx Z → Bool) :=
  push (fun q : (ι → Bool) × Z => Sum.elim q.1 (toBools q.2)) fun q => V q.2 q.1

omit [Fintype ι] [DecidableEq ι] [Fintype Z] in
theorem joint_injective : Injective fun q : (ι → Bool) × Z => Sum.elim q.1 (toBools q.2) := fun _ _ h =>
  Prod.ext (congrArg (· ∘ Sum.inl) h) (toBools_injective (congrArg (· ∘ Sum.inr) h))

omit [Fintype Z] in
theorem onWires_joint [DecidableEq (Idx Z)] (U : Op (ι → Bool)) (V : Z → Ket (ι → Bool)) :
    onWires .inl U *ᵥ joint V = joint fun z => U *ᵥ V z := by
  refine eq_push joint_injective (fun q => ?_) fun y hy => ?_ <;> simp only [onWires_mulVec, overwrite_inl]
  · exact congrArg (fun v => (U *ᵥ v) q.1) (funext fun v => push_apply joint_injective _ (v, q.2))
  · refine (congrArg (fun v => (U *ᵥ v) _) (funext fun v => push_of_forall_ne _ fun q e => ?_)).trans
      (congrFun (mulVec_zero U) _)
    exact hy (y ∘ Sum.inl, q.2) (funext (Sum.rec (fun _ => rfl) fun j => congrFun e (.inr j)))

variable (Z) in
/-- The qubits `w`, and new ones for the register `Z`. -/
def beside (w : Idx X ↪ ι) : Idx (X × Z) ↪ ι ⊕ Idx Z := w.sumMap (.refl _)

theorem placeKet_beside (w : Idx X ↪ ι) (V : Z → Ket X) :
    placeKet (beside Z w) (fun q => V q.2 q.1) = joint fun z => placeKet w (V z) := by
  have inj : Injective (Prod.map (pad w ∘ toBools) id : X × Z → _) := (pad_toBools_injective w).prodMap injective_id
  have fibres : (fun q : (ι → Bool) × Z => placeKet w (V q.2) q.1) = push _ fun q : X × Z => V q.2 q.1 :=
    eq_push inj (fun q => push_apply (pad_toBools_injective w) _ q.1) fun q h =>
      push_of_forall_ne _ fun x e => h (x, q.2) (Prod.ext e rfl)
  rw [joint, fibres, push_push inj joint_injective]
  exact congrArg (push · _) (funext fun q => (congrArg _ (qubits_pair q.1 q.2)).trans (pad_sumMap w _ _))

theorem normSq_joint_sub [DecidableEq (Idx Z)] (V V' : Z → Ket (ι → Bool)) :
    normSq (joint V - joint V') = ∑ z, normSq (V z - V' z) := by
  rw [joint, joint, ← map_sub, normSq_push joint_injective, normSq_eq_sum_snd]
  exact Finset.sum_congr rfl fun z _ => congrArg normSq (funext fun _ => rfl)

/-- The errors for different values of a register that the circuit does not touch are orthogonal. -/
theorem deviation_beside [DecidableEq (Idx Z)] (C : QCircuit toffoliHadamard ι) (w : Idx X ↪ ι) (w' : Idx Y ↪ ι) (V : Z → Ket X)
    (V' : Z → Ket Y) : deviation (C.relabel .inl) (beside Z w) (beside Z w') (fun q => V q.2 q.1) (fun q => V' q.2 q.1) ^ 2 =
      ∑ z, deviation C w w' (V z) (V' z) ^ 2 := by
  simp only [deviation, norm₂_sq]
  rw [placeKet_beside w V, placeKet_beside w' V', QCircuit.op_relabel, onWires_joint, normSq_joint_sub]

theorem deviation_smul (C : QCircuit toffoliHadamard ι) (w : Idx X ↪ ι) (w' : Idx Y ↪ ι) (c : ℂ) (ψ : Ket X) (φ : Ket Y) :
    deviation C w w' (c • ψ) (c • φ) = ‖c‖ * deviation C w w' ψ φ := by
  simp only [deviation, LinearMap.map_smul, mulVec_smul, ← smul_sub, norm₂_smul]

/-- So the input may be entangled with such a register. -/
theorem Takes.superpose (h : Takes p s ψ φ) (a : J → Ket Z) (ha : ∀ j, normSq (a j) ≤ 1) (input : J → Z → I) :
    Takes p s (fun j (q : X × Z) => (a j q.2 • ψ (input j q.2)) q.1) fun j (q : Y × Z) => (a j q.2 • φ (input j q.2)) q.1 := by
  classical
  obtain ⟨ι, _, _, C, w, w', size, h⟩ := h
  refine ⟨ι ⊕ Idx Z, inferInstance, inferInstance, C.relabel .inl, beside Z w, beside Z w', (C.length_relabel _).trans_le size,
    fun j => le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_⟩
  rw [deviation_beside C w w' (fun z => a j z • ψ (input j z)) fun z => a j z • φ (input j z)]
  simp only [deviation_smul, mul_pow]
  calc _ ≤ ∑ z, ‖a j z‖ ^ 2 * ((s : ℝ) / 2 ^ p) ^ 2 := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by rw [deviation]; exact norm₂_nonneg _) (h (input j z)) 2) (sq_nonneg _)
    _ = normSq (a j) * ((s : ℝ) / 2 ^ p) ^ 2 := by rw [normSq, Finset.sum_mul]
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (ha j)

end SymmetricActions.Quantum
