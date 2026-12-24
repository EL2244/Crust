import QuantumOracleQueries.Background.Compiling.Rules
import Shared.Quantum.Circuits.Phases

/-!
# Circuits of one gate, and a layer of Hadamard gates

The name of the gate and its qubits may be computed. Every other circuit is put together from these.
-/

noncomputable section
namespace QuantumOracleQueries.Compiles
open Matrix Function Complexity Shared.Quantum

variable {α M : Type} [Coded M] {e : α → Tree} {O : M → QGate}
  {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)]

/-- A single gate. -/
protected theorem gateOn {name : α → ℕ ⊕ M} {l : ∀ a, List (ι a)} (hι : Listed e ι) (hname : PTime e name) (hl : PTime e l) :
    Compiles e (fun a => gateOn (Sum.elim numberedGate O (name a)) (l a)) O :=
  of_circuit (κ := fun _ => Unit) (code := fun a => [(name a, l a)]) (fun _ => Embedding.inl) hι (.const Unit) (by ptime)
    PTime.var.inl fun a => by rw [circuitOp_singleton]; exact implements_onWires_inl _

/-- The standard gate with the number `k`. -/
theorem standardGate (k : ℕ) {l : ∀ a, List (ι a)} (hι : Listed e ι) (hl : PTime e l) :
    Compiles e (fun a => gateOn (numberedGate k) (l a)) O :=
  Compiles.gateOn (name := fun _ => .inl k) hι (.const _) hl

/-- A standard gate on numbered qubits. -/
protected theorem gateAt {n k : α → ℕ} {l : α → List ℕ} (hn : PTime e n) (hk : PTime e k) (hl : PTime e l) :
    Compiles e (fun a => gateAt (n a) (numberedGate (k a)) (l a)) O := by
  refine .cases (c := fun a => ∀ i ∈ l a, i < n a) (by ptime) ?_
    ((Compiles.one (.fin hn.restrict)).congr fun p => gateAt_of_outOfRange _ p.2)
  refine (Compiles.gateOn (l := fun p => (l p.1).attach.map fun i => (⟨i.1, p.2 _ i.2⟩ : Fin (n p.1))) (.fin hn.restrict)
    hk.restrict.inl (by ptime)).congr fun p => ?_
  rw [← gateAt_map_val, List.map_map]
  exact congrArg _ (List.attach_map_subtype_val _).symm

protected theorem hadamardOn {i : ∀ a, ι a} (hι : Listed e ι) (hi : PTime e i) : Compiles e (fun a => hadamardOn (i a)) O :=
  (standardGate 3 hι (hi.cons .nil)).congr fun a => (gateOn_ofFn .hadamard (wire₁ (i a))).symm

/-- A Hadamard gate on every qubit. -/
protected theorem hadamardTransform (hι : Listed e ι) : Compiles e (fun a => hadamardTransform (ι a)) O := by
  obtain ⟨H, hH⟩ : ∃ H : Op (Fin 1 → Bool), QGate.hadamard.matrix = H := ⟨_, rfl⟩
  refine (accumulate (V := fun _ i => hadamardOn i) (fun a s => qubitwise fun i : ι a => if i ∈ s then H else 1) hι hι
    (.hadamardOn (hι.pull _ ptree_ext) .var) (fun a => by simpa using qubitwise_one) fun a s i new => ?_).congr fun a => ?_
  · rw [show hadamardOn i = onWires (wire₁ i) H from congrArg _ hH, onWires_wire₁, qubitwise_mul]
    exact congrArg qubitwise (funext fun j => by by_cases same : j = i <;> simp [same, new])
  · exact congrArg qubitwise (funext fun i => hH.trans (ite_eq_left (Finset.mem_univ i)).symm)

end QuantumOracleQueries.Compiles
