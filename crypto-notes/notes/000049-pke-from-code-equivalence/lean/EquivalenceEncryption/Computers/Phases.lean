import EquivalenceEncryption.Computers.Ancillas
import Shared.Complexity.PolyTime.Circuit.Netlist

/-! # A classical computation as a phase

A quantum computer can multiply each basis vector |z⟩ by an eighth root of unity that a classical machine computes from `z`.
This is Bennett's method: evaluate the machine's Boolean circuit with one ancilla for each gate, apply a phase gate to the result,
and run the evaluation backwards. -/

noncomputable section
namespace EquivalenceEncryption.Circuits
open Matrix Function Complexity Shared.Quantum

/-! ## One Boolean gate -/

section OneGate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {one i j t : ι}

theorem gateOp_not (t : ι) : gateOp (0, [t]) = basisMap fun z => update z t (!z t) :=
  (gateOp_ofFn 0 (wire₁ t)).trans (onWires_not _)

theorem gateOp_cnot (h : i ≠ t) : gateOp (1, [i, t]) = basisMap fun z => update z t (z t ^^ z i) :=
  (gateOp_ofFn 1 (wire₂ i t h)).trans (onWires_cnot _)

theorem gateOp_toffoli (hij : i ≠ j) (hi : i ≠ t) (hj : j ≠ t) :
    gateOp (2, [i, j, t]) = basisMap fun z => update z t (z t ^^ (z i && z j)) :=
  (gateOp_ofFn 2 (wire₃ i j t hij hi hj)).trans (onWires_toffoli _)

omit [DecidableEq ι] in
theorem gateOp_hadamard (t : ι) : gateOp (3, [t]) = hadamardOn t := gateOp_ofFn 3 (wire₁ t)

omit [DecidableEq ι] in
theorem gateOp_phase (k : ℕ) (t : ι) : gateOp (k + 4, [t]) = eighthTurns fun z => if z t then k else 0 :=
  (gateOp_ofFn (k + 4) (wire₁ t)).trans
    ((congrArg (onWires (wire₁ t)) (QGate.phase_matrix_eq_eighthTurns k)).trans (onWires_diagonal _ _))

/-- Adds `c` times the product of the qubits `i` and `j` to the qubit `t`. -/
def addProduct (c : Bool) (i j t : ι) : List (Gate ι) := if c then [if i = j then (1, [i, t]) else (2, [i, j, t])] else []

theorem addProduct_mulVec (hi : i ≠ t) (hj : j ≠ t) (c : Bool) (z : ι → Bool) :
    circuitOp (addProduct c i j t) *ᵥ ket z = ket (update z t (z t ^^ (c && z i && z j))) := by
  unfold addProduct
  split_ifs with hc hij
  · rw [circuitOp_cons, circuitOp_nil, Matrix.mul_one, gateOp_cnot hi, basisMap_mulVec_ket]
    simp [hc, hij]
  · rw [circuitOp_cons, circuitOp_nil, Matrix.mul_one, gateOp_toffoli hij hi hj, basisMap_mulVec_ket]
    simp [hc]
  · rw [circuitOp_nil, one_mulVec]
    simp [hc]

/-- Adds any function of the qubits `i` and `j` to the qubit `t`, one monomial at a time. The qubit `one` holds 1. -/
def addFunction (f : Bool → Bool → Bool) (one i j t : ι) : List (Gate ι) :=
  addProduct (f false false) one one t ++ addProduct (f false false ^^ f true false) i i t ++
    addProduct (f false false ^^ f false true) j j t ++
    addProduct (f false false ^^ f true false ^^ f false true ^^ f true true) i j t

theorem addFunction_mulVec (f : Bool → Bool → Bool) {z : ι → Bool} (set : z one = true) (blank : z t = false) (hi : i ≠ t)
    (hj : j ≠ t) : circuitOp (addFunction f one i j t) *ᵥ ket z = ket (update z t (f (z i) (z j))) := by
  have ho : one ≠ t := fun h => by simp [h, blank] at set
  simp only [addFunction, circuitOp_append, ← mulVec_mulVec]
  rw [addProduct_mulVec hi hj, addProduct_mulVec hj hj, addProduct_mulVec hi hi, addProduct_mulVec ho ho]
  simp only [update_idem, update_self, update_of_ne hi, update_of_ne hj, update_of_ne ho, set, blank]
  congr 2
  cases z i <;> cases z j <;> cases f false false <;> cases f true false <;> cases f false true <;> cases f true true <;> rfl

end OneGate

/-! ## A Boolean circuit -/

section Netlist
variable {ι : Type} {s : ℕ} (N : Gates ι Unit s) (x : ι → Bool)

@[local simp] theorem toBool_zero : F2.toBool 0 = false := by decide

/-- There is a qubit for each input, each constant and each gate. -/
abbrev Wire (ι : Type) (s : ℕ) : Type := ι ⊕ F2 ⊕ Fin s

/-- The contents of the qubits once the first `j` gates have been evaluated. -/
def wiresAfter (j : ℕ) (v : Wire ι s) : Bool :=
  let input := fun i => F2.ofBool (x i)
  F2.toBool (v.elim input (Sum.elim id fun g => if g.val < j then N.value input g else 0))

variable [DecidableEq ι]

/-- A gate that names itself as an argument reads a zero, so it may as well read the constant. -/
def argument (g : Fin s) (v : Wire ι s) : Wire ι s := if v = .inr (.inr g) then .inr (.inl 0) else v

def evaluateGate (g : Fin s) : List (Gate (Wire ι s)) :=
  addFunction (fun a b => F2.toBool (N.op g (F2.ofBool a) (F2.ofBool b))) (.inr (.inl 1))
    (argument g (N.left g)) (argument g (N.right g)) (.inr (.inr g))

/-- Sets the constant 1, and then evaluates the gates in order. -/
def evaluate : List (Gate (Wire ι s)) := (List.finRange s).reverse.flatMap (evaluateGate N) ++ [(0, [.inr (.inl 1)])]

variable [Fintype ι]

theorem evaluateGate_mulVec (g : Fin s) :
    circuitOp (evaluateGate N g) *ᵥ ket (wiresAfter N x g) = ket (wiresAfter N x (g + 1)) := by
  have other (v : Wire ι s) : argument g v ≠ .inr (.inr g) := by unfold argument; split_ifs with h <;> simp [h]
  have same (v : Wire ι s) : wiresAfter N x g (argument g v) = wiresAfter N x g v := by
    unfold argument
    split_ifs with h
    · simp [h, wiresAfter]
    · rfl
  rw [evaluateGate, addFunction_mulVec _ (by simp [wiresAfter]) (by simp [wiresAfter]) (other _) (other _), same, same]
  refine congrArg ket (funext fun v => ?_)
  by_cases h : v = .inr (.inr g)
  · simp [h, wiresAfter, Gates.value.eq_1 N _ g]
  · rw [update_of_ne h]
    rcases v with i | c | g'
    · rfl
    · rfl
    · have ne : g'.val ≠ g.val := fun e => h (by rw [Fin.ext e])
      simp only [wiresAfter, Sum.elim_inr, show g'.val < g + 1 ↔ g'.val < g by omega]

theorem evaluate_mulVec : circuitOp (evaluate N) *ᵥ ket (Sum.elim x fun _ => false) = ket (wiresAfter N x s) := by
  have start : update (Sum.elim x fun _ => false) (.inr (.inl 1)) true = wiresAfter N x 0 := by
    funext v
    rcases v with i | c | g
    · simp [wiresAfter]
    · rcases F2.eq_zero_or_one c with rfl | rfl <;> simp [wiresAfter]
    · simp [wiresAfter]
  have steps (j : ℕ) (le : j ≤ s) :
      circuitOp (((List.finRange s).take j).reverse.flatMap (evaluateGate N)) *ᵥ ket (wiresAfter N x 0) =
        ket (wiresAfter N x j) := by
    induction j with
    | zero => exact one_mulVec _
    | succ j ih =>
      have next : (List.finRange s).take (j + 1) = (List.finRange s).take j ++ [⟨j, le⟩] := by
        rw [List.take_succ_eq_append_getElem (by simpa using le)]
        simp
      rw [next, List.reverse_append, List.flatMap_append, circuitOp_append, ← mulVec_mulVec, ih (by omega),
        List.reverse_singleton, List.flatMap_singleton]
      exact evaluateGate_mulVec N x ⟨j, le⟩
  rw [← steps s le_rfl, List.take_of_length_le (by simp), evaluate, circuitOp_append, ← mulVec_mulVec, circuitOp_cons,
    circuitOp_nil, Matrix.mul_one, gateOp_not, basisMap_mulVec_ket, ← start]
  rfl

end Netlist

/-! ## Phases -/

theorem eighthTurns_mulVec_ket {ι : Type} [Fintype ι] [DecidableEq ι] (θ : (ι → Bool) → ℕ) (z : ι → Bool) :
    eighthTurns θ *ᵥ ket z = eighthTurn ^ θ z • ket z := by
  rw [eighthTurns, ket, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul']

variable {α : Type} {e : α → Tree} {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]

/-- A fixed phase on the strings that pass a polynomial-time test. -/
theorem applicable_phase_if (k : ℕ) {test : ∀ a, (ι a → Bool) → Bool} (hι : Listed e ι)
    (fast : PTime (ext e fun a => ι a → Bool) fun x => test x.1 x.2) :
    Applicable e fun a => eighthTurns fun z => if test a z then k else 0 := by
  obtain ⟨N, hN, computes⟩ := PTime.exists_netlist (e := e)
    (f := fun a (x : ι a → F2) (_ : Unit) => F2.ofBool (test a fun i => F2.toBool (x i))) (by polytime) hι (.const Unit)
  have size := hN.sigmaFst
  have gates := hN.sigmaSnd
  have forwards : Buildable e fun a => circuitOp (evaluate (N a).2) := .of_circuit (by polytime)
  have phase : Buildable e fun a => circuitOp [(k + 4, [(N a).2.out ()])] := .of_circuit (by polytime)
  obtain ⟨undo, backwards, inverse⟩ := forwards.exists_inverse
  refine BuildableWith.applicable (κ := fun a => F2 ⊕ Fin (N a).1) ⟨_, backwards.mul (phase.mul forwards), fun a x => ?_⟩
    (.sum (.const F2) (.fin size))
  have result : wiresAfter (N a).2 x (N a).1 ((N a).2.out ()) = test a x := by
    simpa [wiresAfter, Netlist.run, Gates.run] using congrArg F2.toBool (congrFun₂ (computes a) (fun i => F2.ofBool (x i)) ())
  have expected : (fun z : Wire (ι a) (N a).1 → Bool =>
      eighthTurns (fun z => if test a z then k else 0) (z ∘ Sum.inl) x * zeros (z ∘ Sum.inr)) =
      eighthTurn ^ (if test a x then k else 0) • inputState x zeros := by
    ext z
    by_cases h : z ∘ Sum.inl = x <;> simp [eighthTurns, inputState, ket_def, h]
  dsimp only
  rw [expected, inputState_zeros, ← mulVec_mulVec, ← mulVec_mulVec, evaluate_mulVec, circuitOp_cons, circuitOp_nil,
    Matrix.mul_one, gateOp_phase, eighthTurns_mulVec_ket, result, mulVec_smul, ← evaluate_mulVec, mulVec_mulVec, inverse,
    one_mulVec]

/-- **Any phase that is computed in polynomial time can be applied.** Only its three lowest binary digits matter. -/
theorem applicable_eighthTurns {θ : ∀ a, (ι a → Bool) → ℕ} (hι : Listed e ι)
    (fast : PTime (ext e fun a => ι a → Bool) fun x => θ x.1 x.2) : Applicable e fun a => eighthTurns (θ a) := by
  have digit (k : ℕ) := applicable_phase_if k (test := fun a z => decide (θ a z / k % 2 = 1)) hι (by polytime)
  refine (((digit 1).mul (digit 2)).mul (digit 4)).congr fun a => ?_
  rw [eighthTurns_mul, eighthTurns_mul]
  refine congrArg diagonal (funext fun z => (pow_eq_pow_mod _ eighthTurn_pow_eight).trans (congrArg _ ?_))
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

end EquivalenceEncryption.Circuits
