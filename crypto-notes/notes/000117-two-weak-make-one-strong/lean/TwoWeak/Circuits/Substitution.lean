import TwoWeak.Circuits.Approximation
import TwoWeak.Circuits.Tests
import Shared.Quantum.Circuits.GateSets

/-!
# Answering a distinguisher's queries with a circuit

A reduction runs a given distinguisher, and answers each of its queries with a small circuit that has oracle gates of its own.

The paper ignores the negligible error that the circuits of an efficient family may have. Here it is carried along, as an error of
at most `|δ|` for each gate and ancilla. Exact circuits are the case `δ = 0`.
-/

noncomputable section
namespace TwoWeak.Access
open Function Matrix Shared.Quantum
variable {Name G α ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Access Name G} {δ : ℝ}
  {s s' c q q' Q Q' : ℕ}

/-! ## Circuits for an operator that depends on the oracle -/

/-- One circuit, with `s` gates and ancillas and `q` queries, applies the unitary `U g` whenever its oracle is `g`. -/
def Realizes (A : Access Name G) (δ : ℝ) (U : G → Op (ι → Bool)) (s q : ℕ) : Prop :=
  ∃ (a : ℕ) (C : A.Circuit (ι ⊕ Fin a)), C.length + a ≤ s ∧ C.queries ≤ q ∧
    ∀ g, IsUnitary (U g) ∧ IsUnitary (C.op (A.oracle g)) ∧ Approximates (s * |δ|) (C.op (A.oracle g)) (U g)

namespace Realizes
variable {U U' : G → Op (ι → Bool)}

theorem of_circuit (C : A.Circuit (ι ⊕ κ)) (size : C.length + Fintype.card κ ≤ s) (few : C.queries ≤ q)
    (h : ∀ g, IsUnitary (U g) ∧ IsUnitary (C.op (A.oracle g)) ∧ Approximates (s * |δ|) (C.op (A.oracle g)) (U g)) :
    A.Realizes δ U s q := by
  refine ⟨_, C.relabel ((Embedding.refl ι).sumMap (Fintype.equivFin κ).toEmbedding), by simpa using size, by simpa using few,
    fun g => ?_⟩
  rw [QOracleCircuit.op_relabel]
  exact ⟨(h g).1, (h g).2.1.onWires _, by simpa only [onWires_refl] using (h g).2.2.relabel (.refl ι) _⟩

theorem mono : A.Realizes δ U s q → s ≤ s' → q ≤ q' → A.Realizes δ U s' q'
  | ⟨a, C, size, few, h⟩, larger, more =>
    ⟨a, C, size.trans larger, few.trans more, fun g => ⟨(h g).1, (h g).2.1, (h g).2.2.mono (by gcongr)⟩⟩

protected theorem congr (h : A.Realizes δ U s q) (same : ∀ g, U g = U' g) : A.Realizes δ U' s q := funext same ▸ h

/-- A circuit without queries. -/
theorem of_approximates {V : Op (ι → Bool)} (C : QCircuit (gatesOn 2) (ι ⊕ κ)) (size : C.length + Fintype.card κ ≤ s)
    (unitary : IsUnitary V) (close : Approximates (s * |δ|) C.op V) : A.Realizes δ (fun _ => V) s 0 :=
  of_circuit (C.map .gate) (by simpa using size) (by simp) fun _ => by
    rw [QOracleCircuit.op_map_gate]
    exact ⟨unitary, C.isUnitary_op (invertibleGates_gatesOn 2).unitary, close⟩

protected theorem const {V : Op (ι → Bool)} {a d : ℕ} (h : Implementable (gatesOn 2) V s a d) :
    A.Realizes δ (fun _ => V) (s + a) 0 :=
  let ⟨C, size, _, exact⟩ := h
  of_approximates C (by simpa using size) (h.isUnitary (invertibleGates_gatesOn 2).unitary)
    ((Approximates.of_implements exact).mono (by positivity))

protected theorem one : A.Realizes δ (fun _ => (1 : Op (ι → Bool))) 0 0 := .const (.one (s := 0) (a := 0) (d := 0))

protected theorem circuit (unitary : A.HasUnitaryOracles) (C : A.Circuit ι) :
    A.Realizes δ (fun g => C.op (A.oracle g)) C.length C.queries := by
  refine ⟨0, C.relabel .inl, by simp, by simp, fun g => ⟨Circuit.isUnitary unitary _ g, Circuit.isUnitary unitary _ g, ?_⟩⟩
  rw [QOracleCircuit.op_relabel]
  exact (Approximates.of_implements (implements_onWires_inl _)).mono (by positivity)

protected theorem query (unitary : A.HasUnitaryOracles) (a : Name) : A.Realizes δ (fun g => A.oracle g a) 1 1 := by
  simpa [QOracleCircuit.op] using Realizes.circuit (δ := δ) unitary [.query a (.refl _)]

protected theorem mul : A.Realizes δ U s q → A.Realizes δ U' s' q' → A.Realizes δ (fun g => U g * U' g) (s + s') (q + q')
  | ⟨a, C, size, few, h⟩, ⟨a', C', size', few', h'⟩ =>
    of_circuit (C'.relabel ((Embedding.refl ι).sumMap .inr) ++ C.relabel ((Embedding.refl ι).sumMap .inl))
      (by simp; omega) (by simp; omega) fun g => by
        rw [QOracleCircuit.op_append, QOracleCircuit.op_relabel, QOracleCircuit.op_relabel, Nat.cast_add, add_mul]
        exact ⟨(h g).1.mul (h' g).1, ((h g).2.1.onWires _).mul ((h' g).2.1.onWires _),
          (h g).2.2.mul (h' g).2.2 (h g).2.1 (h' g).1⟩

protected theorem onWires (w : ι ↪ κ) : A.Realizes δ U s q → A.Realizes δ (fun g => onWires w (U g)) s q
  | ⟨a, C, size, few, h⟩ => ⟨a, C.relabel (w.sumMap (.refl _)), by simpa using size, by simpa using few, fun g => by
    rw [QOracleCircuit.op_relabel]
    exact ⟨(h g).1.onWires w, (h g).2.1.onWires _, (h g).2.2.relabel w _⟩⟩

/-- Qubits that start in |0⟩ can be counted as ancillas. -/
theorem hide {V : G → Op (ι ⊕ κ → Bool)} (hV : A.Realizes δ V s q) (qubits : Fintype.card κ ≤ s')
    (unitary : ∀ g, IsUnitary (U g)) (close : ∀ g, Approximates (s' * |δ|) (V g) (U g)) : A.Realizes δ U (s + s') q :=
  let ⟨a, C, size, few, h⟩ := hV
  of_circuit (C.relabel (Equiv.sumAssoc ι κ (Fin a)).toEmbedding) (by simp; omega) (by simpa using few) fun g => by
    rw [QOracleCircuit.op_relabel, Nat.cast_add, add_mul]
    exact ⟨unitary g, (h g).2.1.onWires _, (h g).2.2.trans (close g)⟩

/-- Every oracle gate of `C` is replaced by a circuit. -/
theorem substitute {O : G → ∀ a, Op (Block (A.arity a))} (each : ∀ a, A.Realizes δ (O · a) c q) (C : A.Circuit ι) :
    A.Realizes δ (fun g => C.op (O g)) (C.length + C.queries * c) (C.queries * q) := by
  induction C with
  | nil => exact Realizes.one.mono (Nat.zero_le _) (Nat.zero_le _)
  | cons gate C ih =>
    rcases gate with gate | ⟨a, w⟩
    · exact (ih.mul (.const (.gate (a := 0) gate.mem gate.wires))).mono (by simp) (by simp)
    · exact (ih.mul ((each a).onWires w)).mono (by simp [Nat.succ_mul]; omega) (by simp [Nat.succ_mul])

end Realizes

/-! ## Distinguishers with a small error -/

/-- `p` is within `s |δ|` of the acceptance probability of an `(s, Q)`-distinguisher. -/
def IsNearTest (A : Access Name G) (δ : ℝ) (s Q : ℕ) (p : G → ℝ) : Prop :=
  ∃ p', A.IsTest s Q p' ∧ ∀ g, |p' g - p g| ≤ s * |δ|

variable {p : G → ℝ}

namespace IsNearTest

theorem mono (h : A.IsNearTest δ s Q p) (size : s ≤ s') (few : Q ≤ Q') : A.IsNearTest δ s' Q' p :=
  h.imp fun _ h => ⟨h.1.mono size few, fun g => (h.2 g).trans (by gcongr)⟩

theorem isTest : A.IsNearTest 0 s Q p → A.IsTest s Q p
  | ⟨_, test, close⟩ => test.congr fun g => by simpa [sub_eq_zero] using close g

protected theorem ex (μ : Law α) {f : α → G → ℝ} (h : ∀ a ∈ μ.support, A.IsNearTest δ s Q (f a)) :
    A.IsNearTest δ s Q fun g => μ.ex (f · g) := by
  choose! f' test close using h
  refine ⟨_, IsTest.ex μ test, fun g => ?_⟩
  rw [← Law.ex_sub]
  exact (μ.abs_ex_le _).trans (μ.ex_le_const_support fun a mem => close a mem g)

theorem one_sub (unitary : A.HasUnitaryOracles) : A.IsNearTest δ s Q p → A.IsNearTest δ (s + 1) Q fun g => 1 - p g
  | ⟨_, test, close⟩ => ⟨_, test.one_sub unitary, fun g => by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact (close g).trans (mul_le_mul_of_nonneg_right (by simp) (abs_nonneg δ))⟩

end IsNearTest

/-- Apply the operator to an advice state, and measure the qubit `i`. -/
theorem Realizes.isNearTest {U : G → Op (ι → Bool)} (h : A.Realizes δ U s q) {σ : Ket (ι → Bool)} (unit : IsState σ) (i : ι) :
    A.IsNearTest δ (s + Fintype.card ι) q fun g => outcomeProb (U g *ᵥ σ) (· i = true) :=
  let ⟨a, C, size, few, runs⟩ := h
  ⟨_, isTest_circuit C (unit.sideBySide isState_zeros) (.inl i) (by simp; omega) few, fun g =>
    ((runs g).2.2.abs_outcomeProb_sub_le (runs g).2.1 (runs g).1 unit (· i = true)).trans
      (mul_le_mul_of_nonneg_right (by simp) (abs_nonneg δ))⟩

/-- If the oracles for `f g` have circuits with queries to `g`, then a distinguisher can be run on `f g`. -/
theorem IsTest.substitute (h : A.IsTest s Q p) {f : G → G} (each : ∀ a, A.Realizes δ (fun g => A.oracle (f g) a) c q) :
    A.IsNearTest δ (s + Q * c) (Q * q) fun g => p (f g) := by
  refine h.induction (P := fun p => A.IsNearTest δ (s + Q * c) (Q * q) fun g => p (f g)) (fun ι _ _ C σ i unit size few => ?_)
    fun _ μ _ => .ex μ
  exact ((Realizes.substitute each C).isNearTest unit i).mono (by linarith [Nat.mul_le_mul_right c few])
    (Nat.mul_le_mul_right q few)

end TwoWeak.Access
