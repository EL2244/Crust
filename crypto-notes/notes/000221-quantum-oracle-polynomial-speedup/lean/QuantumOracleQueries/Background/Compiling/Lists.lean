import QuantumOracleQueries.Background.Compiling.Defs

/-!
# Circuits as lists of gates

Lists can be joined, moved to other qubits and reversed. On numbered qubits they are the circuits of the shared library's
uniform algorithms.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Function Shared.Quantum

variable {N N' ι κ : Type}

/-! ## One gate -/

theorem exists_eq_ofFn_iff {k : ℕ} {l : List ι} : (∃ w : Fin k ↪ ι, l = List.ofFn w) ↔ l.length = k ∧ l.Nodup := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨List.length_ofFn, List.nodup_ofFn.2 w.injective⟩
  · rintro ⟨rfl, distinct⟩
    exact ⟨⟨l.get, List.nodup_iff_injective_get.1 distinct⟩, (List.ofFn_get l).symm⟩

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem gateOn_ofFn (g : QGate) (w : Fin g.arity ↪ ι) : gateOn g (List.ofFn w) = onWires w g.matrix := by
  have h : ∃ u : Fin g.arity ↪ ι, List.ofFn w = List.ofFn u := ⟨w, rfl⟩
  exact (dite_eq_left h).trans (congrArg (onWires · g.matrix) (DFunLike.coe_injective (List.ofFn_injective h.choose_spec).symm))

theorem gateOn_of_malformed {g : QGate} {l : List ι} (h : ¬(l.length = g.arity ∧ l.Nodup)) : gateOn g l = 1 :=
  dite_eq_right (mt exists_eq_ofFn_iff.1 h)

theorem gateOn_map (w : ι ↪ κ) (g : QGate) (l : List ι) : gateOn g (l.map w) = onWires w (gateOn g l) := by
  by_cases h : l.length = g.arity ∧ l.Nodup
  · obtain ⟨u, rfl⟩ := exists_eq_ofFn_iff.2 h
    rw [gateOn_ofFn, onWires_onWires, List.map_ofFn]
    exact gateOn_ofFn g (u.trans w)
  · rw [gateOn_of_malformed h, onWires_one, gateOn_of_malformed]
    rwa [List.length_map, List.nodup_map_iff w.injective]

theorem gateAt_map_val {n : ℕ} (g : QGate) (l : List (Fin n)) : gateAt n g (l.map Fin.val) = gateOn g l := by
  by_cases h : ∃ w : Fin g.arity ↪ Fin n, l = List.ofFn w
  · obtain ⟨w, rfl⟩ := h
    rw [gateOn_ofFn, List.map_ofFn]
    exact gateAt_ofFn g w
  · rw [gateOn, dite_eq_right h]
    refine dite_eq_right fun ⟨w, eq⟩ => h ⟨w, ?_⟩
    exact List.map_injective_iff.2 Fin.val_injective (eq.trans List.map_ofFn.symm)

theorem gateAt_of_outOfRange {n : ℕ} {l : List ℕ} (g : QGate) (h : ¬∀ i ∈ l, i < n) : gateAt n g l = 1 :=
  dite_eq_right fun ⟨w, eq⟩ => h (by simp [eq])

theorem gateOn_inv (g : QGate) (l : List ι) : gateOn g.inv l = (gateOn g l)ᴴ := by
  by_cases h : l.length = g.arity ∧ l.Nodup
  · obtain ⟨w, rfl⟩ := exists_eq_ofFn_iff.2 h
    rw [gateOn_ofFn g, conjTranspose_onWires]
    exact gateOn_ofFn g.inv w
  · rw [gateOn_of_malformed h, gateOn_of_malformed (g := g.inv) h, conjTranspose_one]

theorem isUnitary_standardGate : ∀ g : ℕ ⊕ Empty, IsUnitary (Sum.elim numberedGate Empty.elim g).matrix
  | .inl k => invertibleGates_standardGates.unitary _ (numberedGate_mem k)

/-- The number of the inverse of a standard gate. The first four are their own inverses, and `T⁸ = 1`. -/
def inverseNumber (k : ℕ) : ℕ := if k < 4 then k else 7 * (k - 4) + 4

theorem numberedGate_inverseNumber (k : ℕ) : numberedGate (inverseNumber k) = (numberedGate k).inv := by
  have self {g : QGate} (h : g ∈ toffoliHadamard) : g = g.inv :=
    congrArg (QGate.mk g.arity) (selfInverse_of_mem_toffoliHadamard h).2.symm
  match k with
  | 0 => exact self (reversibleGates_subset not_mem_reversibleGates)
  | 1 => exact self (reversibleGates_subset cnot_mem_reversibleGates)
  | 2 => exact self (reversibleGates_subset toffoli_mem_reversibleGates)
  | 3 => exact self hadamard_mem_toffoliHadamard
  | k + 4 =>
    rw [show inverseNumber (k + 4) = 7 * k + 4 from ite_eq_right (by omega), numberedGate, numberedGate, QGate.inv_phase]
    refine congrArg (fun z => QGate.mk 1 (oneQubit 1 0 0 z)) (Eq.symm ?_)
    rw [← one_mul (Complex.exp _), ← Complex.exp_nat_mul_two_pi_mul_I k, ← Complex.exp_add]
    exact congrArg Complex.exp (by push_cast; ring)

/-! ## Many gates -/

variable (gate : N → QGate)

theorem circuitOp_singleton (c : N × List ι) : circuitOp gate [c] = gateOn (gate c.1) c.2 := Matrix.one_mul _

theorem circuitOp_append (code code' : List (N × List ι)) :
    circuitOp gate (code ++ code') = circuitOp gate code' * circuitOp gate code := by
  induction code with
  | nil => exact (Matrix.mul_one _).symm
  | cons c code ih => rw [List.cons_append, circuitOp, circuitOp, ih, Matrix.mul_assoc]

/-- A circuit, moved to other qubits. -/
theorem circuitOp_move (w : ι ↪ κ) (code : List (N × List ι)) :
    circuitOp gate (code.map fun c => (c.1, c.2.map w)) = onWires w (circuitOp gate code) := by
  induction code with
  | nil => exact (onWires_one w).symm
  | cons c code ih => rw [List.map_cons, circuitOp, circuitOp, ih, gateOn_map, onWires_mul]

/-- A circuit, with other names for its gates. -/
theorem circuitOp_rename {gate' : N' → QGate} (name : N → N') (same : ∀ g, gate' (name g) = gate g) (code : List (N × List ι)) :
    circuitOp gate' (code.map fun c => (name c.1, c.2)) = circuitOp gate code := by
  induction code with
  | nil => rfl
  | cons c code ih => rw [List.map_cons, circuitOp, circuitOp, ih, same]

/-- A circuit, run backwards. -/
theorem circuitOp_reverse (inverse : N → N) (h : ∀ g, gate (inverse g) = (gate g).inv) (code : List (N × List ι)) :
    circuitOp gate (code.map fun c => (inverse c.1, c.2)).reverse = (circuitOp gate code)ᴴ := by
  induction code with
  | nil => exact conjTranspose_one.symm
  | cons c code ih =>
    rw [List.map_cons, List.reverse_cons, circuitOp_append, ih, circuitOp_singleton, h, gateOn_inv, circuitOp, conjTranspose_mul]

theorem codeOp_eq_circuitOp {n : ℕ} (code : List (N × List (Fin n))) :
    codeOp gate n (code.map fun c => (c.1, c.2.map Fin.val)) = circuitOp gate code := by
  induction code with
  | nil => rfl
  | cons c code ih => rw [List.map_cons, codeOp, circuitOp, ih, gateAt_map_val]

theorem isUnitary_circuitOp (h : ∀ g, IsUnitary (gate g).matrix) (code : List (N × List ι)) :
    IsUnitary (circuitOp gate code) := by
  induction code with
  | nil => exact isUnitary_one
  | cons c code ih =>
    refine ih.mul ?_
    unfold gateOn
    split_ifs
    exacts [(h _).onWires _, isUnitary_one]

end QuantumOracleQueries
