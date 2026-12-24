import OneWayToHiding.Grover.Gates
import Shared.Quantum.Algorithms.Amplification
import Shared.Quantum.Circuits.Measuring

/-! # Grover's search as an attacker

The paper searches k sets of N inputs with k separate registers. We use one register x, and query the input number x of every set
in one layer. The advantage is the same, sin²(2dθ) with sin²θ = 1/N. -/

noncomputable section
namespace OneWayToHiding.Grover
open Matrix Shared.Quantum Function
variable {a k : ℕ} {X : Type}

/-- The registers of `k` queries, the output qubit and a spare qubit. -/
abbrev Work (a k : ℕ) : Type := Fin k × (Fin a ⊕ Fin 1) ⊕ Bool

instance : Nontrivial (Work a k) := ⟨.inr true, .inr false, by simp⟩

def wires (i : Fin k) : Fin a ⊕ Fin 1 ↪ X ⊕ Work a k := ⟨fun j => .inr (.inl (i, j)), fun _ _ h => by simpa using h⟩

@[simp] theorem wires_apply (i : Fin k) (j : Fin a ⊕ Fin 1) : wires (X := X) i j = .inr (.inl (i, j)) := rfl

/-- The answer qubits start in |-⟩, and all others in |0⟩. -/
def restQubit : Work a k → Ket Bool
  | .inl (_, .inr _) => fun v => (if v then -1 else 1) * uniformKet Bool v
  | _ => ket false

def rest : Ket (Work a k → Bool) := fun c => ∏ r, restQubit r (c r)

theorem isState_rest : IsState (rest (a := a) (k := k)) := (normSq_prod restQubit).trans (Finset.prod_eq_one fun r _ => by
  rcases r with ⟨i, j | j⟩ | r
  · exact normSq_ket _
  · exact (Finset.sum_congr rfl fun v _ => by cases v <;> simp [restQubit]).trans (isState_uniformKet (ι := Bool))
  · exact normSq_ket _)

theorem clear_of_rest {c : Work a k → Bool} (h : rest c ≠ 0) {r : Work a k} (zero : restQubit r = ket false) : c r = false := by
  by_contra ne
  exact h (Finset.prod_eq_zero (Finset.mem_univ r) (zero ▸ ket_of_ne ne))

theorem rest_answer (c : Work a k → Bool) (i : Fin k) (v : Bool) :
    rest (update c (.inl (i, .inr 0)) (xor (c (.inl (i, .inr 0))) v)) = (if v then -1 else 1) * rest c := by
  simp only [rest]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (.inl (i, .inr 0))),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (.inl (i, .inr 0))), ← mul_assoc, update_self]
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun r hr => by rw [update_of_ne (Finset.ne_of_mem_erase hr)])
  cases v <;> cases c (.inl (i, .inr 0)) <;> simp [restQubit, uniformKet]

variable (inputs : Fin k → (X → Bool) → Bits a)

/-- What is written in the input registers for the value `x` of the search register. -/
def code (x : X → Bool) : Work a k → Bool
  | .inl (i, .inl j) => inputs i x j
  | _ => false

variable [Fintype X] [DecidableEq X] (O side : Oracle a 1)

/-- With the inputs written, queries only change signs. -/
theorem queries_kick (L : List (Fin k)) (φ : Ket (X → Bool)) :
    Circuit.op O side ((L.map wires).map .query) *ᵥ (sideBySide φ rest ∘ addCode (code inputs)) =
      sideBySide (fun x => (L.map fun i => if O (inputs i x) 0 then -1 else 1).prod * φ x) rest ∘ addCode (code inputs) := by
  induction L generalizing φ with
  | nil => simp
  | cons i L ih =>
    have one : (Operation.query (wires i)).op O side *ᵥ (sideBySide φ rest ∘ addCode (code inputs)) =
        sideBySide (fun x => (if O (inputs i x) 0 then -1 else 1) * φ x) rest ∘ addCode (code inputs) := ext_elim fun x c => by
      set c' : Work a k → Bool := fun r => xor (c r) (code inputs x r)
      have answered : answer (wires i) O (Sum.elim x c) =
          Sum.elim x (update c (.inl (i, .inr 0)) (xor (c (.inl (i, .inr 0))) (O (input (wires i) (Sum.elim x c)) 0))) := by
        rw [← Sum.update_elim_inr]
        ext q
        by_cases e : q = .inr (.inl (i, .inr 0))
        · rw [e, update_self]; exact answer_output (wires i) O _ 0
        · rw [update_of_ne e]; exact answer_of_ne _ _ _ fun j => Subsingleton.elim 0 j ▸ Ne.symm e
      have erased (v) : (fun r => xor (update c (.inl (i, .inr 0)) (xor (c (.inl (i, .inr 0))) v) r) (code inputs x r)) =
          update c' (.inl (i, .inr 0)) (xor (c' (.inl (i, .inr 0))) v) := by
        ext r
        by_cases e : r = .inl (i, .inr 0)
        · simp [e, c', code]
        · simp only [update_of_ne e, c']
      rw [Operation.op_query, basisMap_mulVec_of_involutive (answer_involutive _ _), Function.comp_apply, answered]
      show φ x * rest (fun r => xor (update c _ _ r) (code inputs x r)) =
        (if O (inputs i x) 0 then -1 else 1) * φ x * rest c'
      rw [erased, rest_answer]
      by_cases h : rest c' = 0
      · simp only [h, mul_zero]
      · rw [show input (wires i) (Sum.elim x c) = inputs i x from funext fun j => by
          simpa [c', code, input] using clear_of_rest h (r := .inl (i, .inl j)) rfl]
        ring
    simp only [List.map_cons, Circuit.op_cons, ← mulVec_mulVec, one, ih, List.prod_cons]
    congr 2; ext x; ring

/-- The oracle marks the values `E` of the search register: for these, an odd number of the `k` answers are 1. -/
def Marks (E : (X → Bool) → Bool) : Prop := ∀ x, ∏ i, (if O (inputs i x) 0 then -1 else 1 : ℂ) = if E x then -1 else 1

/-- One iteration of Grover's search takes one layer. -/
theorem exists_iteration :
    ∃ C : Circuit a 1 (X ⊕ Work a k), C.queries = k ∧ C.HasQueryDepth 1 ∧ ∀ O side E, Marks inputs O E → ∀ φ,
      C.op O side *ᵥ sideBySide φ rest =
        sideBySide (groverIterate (ketbra (uniformKet _) (uniformKet _)) (proj (E · = true)) *ᵥ φ) rest := by
  obtain ⟨write, write₀, write_op⟩ := (ofGates_addCode (code inputs)).exists_circuit a 1
  obtain ⟨spread, spread₀, spread_op⟩ := (ofGates_hadamardTransform (X := X) (W := Work a k)).exists_circuit a 1
  obtain ⟨signs, signs₀, signs_op⟩ := (ofGates_signs (W := Work a k) fun x : X → Bool => x ≠ fun _ => false).exists_circuit a 1
  have layer : IsLayer ((List.finRange k).map (wires (a := a) (X := X))) :=
    List.pairwise_map.2 ((List.nodup_finRange k).imp fun ne i j => by simp [ne])
  have count (L : List (Fin a ⊕ Fin 1 ↪ X ⊕ Work a k)) : Circuit.queries (L.map .query) = L.length := by
    induction L <;> simp [*, Operation.queries, add_comm]
  have after : Circuit.queries (write ++ spread.inv ++ signs ++ spread) = 0 := by simp [write₀, spread₀, signs₀]
  refine ⟨_, ?_, ((Circuit.HasQueryDepth.gates write₀).append (.layer layer)).append (.gates after), fun O side E marks φ => ?_⟩
  · rw [Circuit.queries_append, after, Circuit.queries_append, write₀, count]; simp
  have kicks : (fun x => ((List.finRange k).map fun i => if O (inputs i x) 0 then -1 else 1).prod * φ x) =
      flipSign (proj (E · = true)) *ᵥ φ := by
    ext x; rw [flipSign_proj, mulVec_diagonal, ← marks x, Fin.prod_univ_def]
  have reflect : (diagonal fun x : X → Bool => if decide (x ≠ fun _ => false) then -1 else 1) = -flipSign (ketbra zeros zeros) := by
    ext x y
    by_cases e : x = y <;> by_cases h : y = fun _ => false <;>
      simp_all [flipSign, ketbra_apply, zeros, ket_apply, Matrix.one_apply, diagonal_apply]
    norm_num
  simp only [Circuit.op_append, Circuit.op_inv, write_op, spread_op, signs_op, ← mulVec_mulVec,
    basisMap_mulVec_of_involutive (addCode_involutive _), queries_kick, comp_assoc, (addCode_involutive _).comp_self, comp_id,
    conjTranspose_onWires, onWires_inl_sideBySide, kicks, reflect, groverIterate, ← hadamardTransform_mulVec_zeros,
    flipSign_ketbra_mulVec isUnitary_hadamardTransform, neg_mulVec, mulVec_neg]

/-- After `d` iterations the state has turned by the angle 2dθ. -/
theorem braket_iterate {ι : Type} [Fintype ι] [DecidableEq ι] {u : Ket ι} (state : IsState u) {E : ι → Prop} {θ : ℝ}
    (angle : outcomeProb u E = Real.sin θ ^ 2) (d : ℕ) :
    braket u (groverIterate (ketbra u u) (proj E) ^ d *ᵥ u) = (Real.cos (2 * d * θ) : ℝ) := by
  have marked : braket u (proj E *ᵥ u) = (Real.sin θ ^ 2 : ℝ) := by
    rw [← angle, outcomeProb_eq_normSq, ← braket_self, braket_mulVec_left, conjTranspose_proj, mulVec_mulVec,
      (isProjection_proj E).mul_self]
  obtain ⟨x, y, eq, hx, hy⟩ := groverIterate_pow_mulVec (S := ketbra u u) (ψ := u) (θ := θ) (isProjection_proj E).mul_self
    (by rw [ketbra_mulVec, state.braket_self, one_smul]) (by rw [ketbra_mulVec, marked]) d
  have : Real.cos (2 * d * θ) = x * Real.sin θ ^ 2 + y * (1 - Real.sin θ ^ 2) := by
    rw [show 2 * d * θ = (2 * d + 1) * θ - θ by ring, Real.cos_sub, ← hx, ← hy, ← Real.cos_sq']; ring
  rw [eq, braket_add_right, braket_smul_right, braket_smul_right, braket_sub_right, marked, state.braket_self, this]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]

/-- At the end she accepts if the search register has left its initial state. -/
theorem exists_verdict : ∃ C : Circuit a 1 (X ⊕ Work a k), C.queries = 0 ∧ ∀ O side φ,
    outcomeProb (C.op O side *ᵥ sideBySide φ rest) (· (.inr (.inr true)) = true) = normSq φ - ‖braket (uniformKet _) φ‖ ^ 2 := by
  let moved (x : X → Bool) (_ : Work a k) : Bool := x ≠ fun _ => false
  obtain ⟨spread, spread₀, spread_op⟩ := (ofGates_hadamardTransform (X := X) (W := Work a k)).exists_circuit a 1
  obtain ⟨report, report₀, report_op⟩ := (ofGates_addCode moved).exists_circuit a 1
  refine ⟨spread.inv ++ report, by simp [spread₀, report₀], fun O side φ => ?_⟩
  have relabel (Ψ E) : outcomeProb (Ψ ∘ addCode moved) (fun z => E (addCode moved z)) = outcomeProb Ψ E :=
    outcomeProb_comp_equiv Ψ E (addCode_involutive moved).toPerm
  rw [Circuit.op_append, Circuit.op_inv, spread_op, report_op, ← mulVec_mulVec, conjTranspose_onWires, onWires_inl_sideBySide,
    basisMap_mulVec_of_involutive (addCode_involutive _), ← relabel,
    ← IsIsometry.normSq_mulVec (IsIsometry.conjTranspose isUnitary_hadamardTransform) φ, ← hadamardTransform_mulVec_zeros,
    braket_mulVec_left, zeros, braket_ket_left, ← outcomeProb_single, ← outcomeProb_add_not _ (· = fun _ => false),
    add_sub_cancel_left]
  generalize (hadamardTransform X)ᴴ *ᵥ φ = ψ
  rw [comp_assoc, (addCode_involutive _).comp_self, comp_id, ← outcomeProb_sideBySide_left ψ (isState_rest (a := a) (k := k))]
  refine outcomeProb_congr _ fun z hz => ?_
  have : z (.inr (.inr true)) = false := clear_of_rest (right_ne_zero_of_mul hz) (r := .inr true) rfl
  simp [addCode, this, moved]

theorem exists_attacker (d : ℕ) : ∃ (A : Attacker a 1) (ψ : Ket (A.Qubit → Bool)), IsState ψ ∧ A.circuit.queries = d * k ∧
    A.circuit.HasQueryDepth d ∧ ∀ O side E θ, Marks inputs O E → outcomeProb (uniformKet (X → Bool)) (E · = true) = Real.sin θ ^ 2 →
      A.accepts ψ O side = Real.sin (2 * d * θ) ^ 2 := by
  obtain ⟨round, round_queries, round_depth, round_op⟩ := exists_iteration inputs
  obtain ⟨last, last₀, last_op⟩ := exists_verdict (a := a) (k := k) (X := X)
  have state : IsState (uniformKet (X → Bool)) := isState_uniformKet
  generalize uniformKet (X → Bool) = u at *
  obtain ⟨C, queries, depth, op⟩ : ∃ C : Circuit a 1 (X ⊕ Work a k),
      C.queries = d * k ∧ C.HasQueryDepth d ∧ ∀ O side E, Marks inputs O E →
      C.op O side *ᵥ sideBySide u rest = sideBySide (groverIterate (ketbra u u) (proj (E · = true)) ^ d *ᵥ u) rest := by
    induction d with
    | zero => exact ⟨[], by simp, .gates rfl, by simp⟩
    | succ d ih =>
      obtain ⟨C, queries, depth, op⟩ := ih
      refine ⟨C ++ round, by simp [queries, round_queries, add_mul], depth.append round_depth, fun O side E marks => ?_⟩
      rw [Circuit.op_append, ← mulVec_mulVec, op O side E marks, round_op O side E marks, pow_succ', mulVec_mulVec]
  refine ⟨⟨_, C ++ last, .inr (.inr true)⟩, sideBySide u rest, state.sideBySide isState_rest, by simp [queries, last₀],
    depth.append (.gates last₀), fun O side E θ marks angle => ?_⟩
  have unit := IsIsometry.isState_mulVec (C.isUnitary_op O side) (state.sideBySide isState_rest)
  rw [op O side E marks, IsState, normSq_sideBySide, isState_rest.normSq_eq, mul_one] at unit
  show outcomeProb (Circuit.op O side (C ++ last) *ᵥ sideBySide u rest) (· (.inr (.inr true)) = true) = _
  rw [Circuit.op_append, ← mulVec_mulVec, op O side E marks, last_op, unit, braket_iterate state angle,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sin_sq]

end OneWayToHiding.Grover
