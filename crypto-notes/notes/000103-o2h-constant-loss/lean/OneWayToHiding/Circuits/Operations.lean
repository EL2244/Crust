import OneWayToHiding.Definitions.Circuits
import Shared.Quantum.Circuits.Gates

/-! # The operations of a circuit

Every operation is unitary. Accesses and queries are involutions of the basis. A circuit can be inverted, and placed among
more qubits. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum Function
variable {a b : ℕ} {Q Q' κ : Type}

/-! ## Accesses and queries are involutions of the basis -/

theorem Access.apply_involutive [DecidableEq Q] (m : Access Q) : Involutive m.apply := fun z => by
  by_cases h : (z ∘ Equiv.swap m.data (m.array (z ∘ m.address))) ∘ m.address = z ∘ m.address
  · have twice (x y : Q) : (z ∘ Equiv.swap x y) ∘ Equiv.swap x y = z := funext fun q => by simp
    have once : m.apply z = z ∘ Equiv.swap m.data (m.array (z ∘ m.address)) := ite_eq_left h
    rw [once, Access.apply]
    simp only [h, twice, ite_true]
  · have once : m.apply z = z := ite_eq_right h
    rw [once, once]

/-- The content of the input register of a query or a test. -/
def input (w : Fin a ⊕ κ ↪ Q) (z : Q → Bool) : Bits a := fun i => z (w (.inl i))

/-- The basis state after a query to `f` on the wires `w`. -/
def answer (w : Fin a ⊕ κ ↪ Q) (f : Bits a → κ → Bool) (z : Q → Bool) : Q → Bool :=
  overwrite w (Sum.elim (input w z) fun k => xor (z (w (.inr k))) (f (input w z) k)) z

section Answer
variable (w : Fin a ⊕ κ ↪ Q) (f : Bits a → κ → Bool) (z : Q → Bool)

@[simp] theorem answer_output (k : κ) : answer w f z (w (.inr k)) = xor (z (w (.inr k))) (f (input w z) k) :=
  overwrite_apply ..

theorem answer_of_ne {q : Q} (h : ∀ k, w (.inr k) ≠ q) : answer w f z q = z q := by
  by_cases hq : q ∈ Set.range w
  · obtain ⟨i | k, rfl⟩ := hq
    · exact overwrite_apply ..
    · exact (h k rfl).elim
  · exact overwrite_of_notMem _ _ _ hq

@[simp] theorem input_answer : input w (answer w f z) = input w z :=
  funext fun _ => answer_of_ne w f z fun _ h => Sum.inr_ne_inl (w.injective h)

theorem answer_involutive : Involutive (answer w f) := fun z => funext fun q => by
  by_cases h : ∃ k, w (.inr k) = q
  · obtain ⟨k, rfl⟩ := h
    simp
  · rw [answer_of_ne _ _ _ (not_exists.1 h), answer_of_ne _ _ _ (not_exists.1 h)]

theorem answer_congr {g : Bits a → κ → Bool} (h : f (input w z) = g (input w z)) : answer w f z = answer w g z := by
  simp only [answer, h]

theorem onWires_xorOracle_eq [Fintype Q] [Fintype κ] : onWires w (xorOracle f) = basisMap (answer w f) :=
  onWires_basisMap w _

end Answer

/-! ## Counting -/

section Counting
variable (p : Prices) (o : Operation a b Q) (C C' : Circuit a b Q)

@[simp] theorem Circuit.cost_nil : Circuit.cost p ([] : Circuit a b Q) = 0 := rfl
@[simp] theorem Circuit.cost_cons : Circuit.cost p (o :: C) = o.cost p + C.cost p := by simp [Circuit.cost]
@[simp] theorem Circuit.cost_append : Circuit.cost p (C ++ C') = C.cost p + C'.cost p := by simp [Circuit.cost]

/-- One for a query, and zero for any other operation. -/
def Operation.queries : Operation a b Q → ℕ
  | .query _ => 1
  | _ => 0

@[simp] theorem Circuit.queries_nil : Circuit.queries ([] : Circuit a b Q) = 0 := rfl
@[simp] theorem Circuit.queries_cons : Circuit.queries (o :: C) = o.queries + C.queries := by
  cases o <;> simp [Circuit.queries, Operation.queries, add_comm]
@[simp] theorem Circuit.queries_append : Circuit.queries (C ++ C') = C.queries + C'.queries := List.countP_append ..

theorem Circuit.le_memory {C : Circuit a b Q} {m : Access Q} (mem : .access m ∈ C) : 2 ^ m.bits ≤ C.memory := by
  unfold Circuit.memory
  refine Finset.single_le_sum (f := fun m : Access Q => 2 ^ m.bits) (fun _ _ => Nat.zero_le _) ?_
  simp only [List.mem_toFinset, List.mem_filterMap]; exact ⟨_, mem, rfl⟩

/-- A circuit with memory 0 is an ordinary circuit. -/
theorem Circuit.no_access_of_memory {C : Circuit a b Q} (h : C.memory = 0) (m : Access Q) : .access m ∉ C := fun mem =>
  (Nat.two_pow_pos m.bits).not_ge (h ▸ le_memory mem)

end Counting

/-! ## Unitarity -/

section Semantics
variable [Fintype Q] [DecidableEq Q] (O side : Oracle a b)

theorem Operation.op_query (w : Fin a ⊕ Fin b ↪ Q) : (Operation.query w).op O side = basisMap (answer w O) :=
  onWires_xorOracle_eq w O

theorem Operation.op_sideQuery (w : Fin a ⊕ Fin b ↪ Q) : (Operation.sideQuery w).op O side = basisMap (answer w side) :=
  onWires_xorOracle_eq w side

theorem Operation.isUnitary_op : ∀ o : Operation a b Q, IsUnitary (o.op O side)
  | .gate g => IsIsometry.onWires g.mem.2 g.wires
  | .access m => isIsometry_basisMap m.apply_involutive.injective
  | .query w => op_query O side w ▸ isIsometry_basisMap (answer_involutive w O).injective
  | .sideQuery w => op_sideQuery O side w ▸ isIsometry_basisMap (answer_involutive w side).injective

@[simp] theorem Circuit.op_nil : Circuit.op O side ([] : Circuit a b Q) = 1 := rfl

theorem Circuit.op_cons (o : Operation a b Q) (C : Circuit a b Q) :
    Circuit.op O side (o :: C) = C.op O side * o.op O side := rfl

theorem Circuit.op_append (C C' : Circuit a b Q) : Circuit.op O side (C ++ C') = C'.op O side * C.op O side := by
  induction C with
  | nil => simp
  | cons o C ih => rw [List.cons_append, op_cons, ih, op_cons, Matrix.mul_assoc]

theorem Circuit.isUnitary_op : ∀ C : Circuit a b Q, IsUnitary (C.op O side)
  | [] => isUnitary_one
  | o :: C => IsIsometry.mul (Circuit.isUnitary_op C) (o.isUnitary_op O side)

end Semantics

/-! ## Running backwards -/

def Operation.inv : Operation a b Q → Operation a b Q
  | .gate g => .gate ⟨g.gate.inv, ⟨g.mem.1, IsIsometry.conjTranspose g.mem.2⟩, g.wires⟩
  | o => o

def Circuit.inv (C : Circuit a b Q) : Circuit a b Q := (C.map Operation.inv).reverse

@[simp] theorem Circuit.inv_nil : Circuit.inv ([] : Circuit a b Q) = [] := rfl

theorem Circuit.inv_cons (o : Operation a b Q) (C : Circuit a b Q) : Circuit.inv (o :: C) = C.inv ++ [o.inv] := by
  simp [Circuit.inv]

theorem Circuit.inv_append (C C' : Circuit a b Q) : Circuit.inv (C ++ C') = C'.inv ++ C.inv := by simp [Circuit.inv]

theorem Operation.op_inv [Fintype Q] [DecidableEq Q] (O side : Oracle a b) :
    ∀ o : Operation a b Q, o.inv.op O side = (o.op O side)ᴴ
  | .gate _ => (conjTranspose_onWires ..).symm
  | .access m => (conjTranspose_basisMap_of_involutive m.apply_involutive).symm
  | .query w => by simp only [Operation.inv, op_query, conjTranspose_basisMap_of_involutive (answer_involutive w O)]
  | .sideQuery w => by simp only [Operation.inv, op_sideQuery, conjTranspose_basisMap_of_involutive (answer_involutive w side)]

theorem Circuit.op_inv [Fintype Q] [DecidableEq Q] (O side : Oracle a b) (C : Circuit a b Q) :
    C.inv.op O side = (C.op O side)ᴴ := by
  induction C with
  | nil => simp
  | cons o C ih => simp [inv_cons, op_append, op_cons, ih, Operation.op_inv]

@[simp] theorem Circuit.cost_inv (p : Prices) (C : Circuit a b Q) : C.inv.cost p = C.cost p := by
  induction C with
  | nil => rfl
  | cons o C ih => cases o <;> simp [inv_cons, ih, Operation.inv, Operation.cost, add_comm]

@[simp] theorem Circuit.queries_inv (C : Circuit a b Q) : C.inv.queries = C.queries := by
  induction C with
  | nil => rfl
  | cons o C ih => cases o <;> simp [inv_cons, ih, Operation.inv, Operation.queries, add_comm]

@[simp] theorem Circuit.access_mem_inv (m : Access Q) (C : Circuit a b Q) : .access m ∈ C.inv ↔ .access m ∈ C := by
  induction C with
  | nil => rfl
  | cons o C ih => cases o <;> simp [inv_cons, ih, Operation.inv, or_comm]

/-! ## A circuit among more qubits -/

@[simp] theorem Operation.cost_map (p : Prices) (e : Q ↪ Q') (o : Operation a b Q) : (o.map e).cost p = o.cost p := by
  cases o <;> rfl

theorem Access.apply_map [DecidableEq Q] [DecidableEq Q'] (e : Q ↪ Q') (m : Access Q) (z : Q' → Bool) :
    (m.map e).apply z = overwrite e (m.apply (z ∘ e)) z := by
  have swapped (x y : Q) : z ∘ Equiv.swap (e x) (e y) = overwrite e ((z ∘ e) ∘ Equiv.swap x y) z := by
    refine (eq_overwrite_iff ..).2 ⟨fun i hi => ?_, funext fun q => ?_⟩
    · exact congrArg z (Equiv.swap_apply_of_ne_of_ne (fun h => hi ⟨x, h.symm⟩) fun h => hi ⟨y, h.symm⟩)
    · simp only [Function.comp_apply, Equiv.swap_apply_def, e.injective.eq_iff]
      split_ifs <;> rfl
  show (if ((z ∘ Equiv.swap (e m.data) (e (m.array ((z ∘ e) ∘ m.address)))) ∘ e) ∘ m.address = (z ∘ e) ∘ m.address then
    z ∘ Equiv.swap (e m.data) (e (m.array ((z ∘ e) ∘ m.address))) else z) = _
  simp only [swapped, overwrite_comp, Access.apply]
  split_ifs
  · rfl
  · exact (overwrite_self e z).symm

theorem Operation.op_map [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] (O side : Oracle a b) (e : Q ↪ Q') :
    ∀ o : Operation a b Q, (o.map e).op O side = onWires e (o.op O side)
  | .gate _ | .query _ | .sideQuery _ => (onWires_onWires ..).symm
  | .access m => (congrArg basisMap (funext (m.apply_map e))).trans (onWires_basisMap e _).symm

end OneWayToHiding
