import QuantumLubyRackoff.Pseudorandom.Reversible
import Shared.Probability.Basic

/-! # Answering the queries of a circuit with another oracle

The new attacker runs the old one, with a small circuit in place of each call. That circuit uses some spare qubits, which it
leaves in |0⟩ for the next call. -/

noncomputable section
namespace QuantumLubyRackoff.Reduction
open Matrix Function Finset Shared.Quantum
open Complexity (Bits Idx Faithful LinearBits)
variable {gates : Set QGate} {X Y X' Y' ι Spare : Type} [Bits X] [Bits Y] [Bits X'] [Bits Y']

section Substitute
variable (answer : Circuit gates X' Y' ((Idx X ⊕ Idx Y) ⊕ Spare))

/-- Puts the circuit `answer` in place of each call. -/
def substitute : Circuit gates X Y ι → Circuit gates X' Y' (ι ⊕ Spare)
  | [] => []
  | .gate g :: C => .gate ⟨g.gate, g.mem, g.wires.trans .inl⟩ :: substitute C
  | .query _ w :: C => answer.relabel (w.sumMap (.refl Spare)) ++ substitute C

theorem queries_substitute (C : Circuit gates X Y ι) : (substitute answer C).queries = answer.queries * C.queries := by
  fun_induction substitute answer C <;> simp [*, mul_add, add_comm]

theorem length_substitute (C : Circuit gates X Y ι) :
    (substitute answer C).length ≤ C.length + answer.length * C.queries := by
  fun_induction substitute answer C <;> simp [mul_add] <;> omega

variable [Fintype ι] [DecidableEq ι] [Fintype Spare] [DecidableEq Spare]

theorem run_substitute {O : X → Y} {O' : X' → Y'} (C : Circuit gates X Y ι)
    (h : C.queries ≠ 0 → Implements (run answer O') (oracleGate O)) (ψ : Ket (ι → Bool)) :
    run (substitute answer C) O' *ᵥ sideBySide ψ zeros = sideBySide (run C O *ᵥ ψ) zeros := by
  induction C generalizing ψ with
  | nil => simp [substitute, QOracleCircuit.op]
  | cons g C ih =>
    rcases g with g | ⟨a, w⟩
    · simp only [substitute, run, QOracleCircuit.op, PlacedGate.op, ← mulVec_mulVec, ← onWires_onWires,
        onWires_inl_sideBySide]
      exact ih (by simpa using h) _
    · rw [substitute, run, QOracleCircuit.op_append, QOracleCircuit.op_relabel, ← mulVec_mulVec,
        ((h (by simp)).relabel w (.refl Spare)).mulVec_eq, ih fun _ => h (by simp), mulVec_mulVec]
      rfl

/-- The qubits of an attacker can be named by any finite type. -/
theorem exists_numbered (C : Circuit gates X Y ι) (output : ι) : ∃ D : CircuitAttacker gates X Y,
    D.circuit.queries = C.queries ∧ D.circuit.length = C.length ∧ D.ancillas = Fintype.card ι ∧
      ∀ O, acceptance D O = outcomeProb (run C O *ᵥ zeros) fun z => z output = true := by
  have e : ι ≃ Empty ⊕ Fin (Fintype.card ι) := Fintype.equivOfCardEq (by simp)
  refine ⟨⟨_, C.relabel e.toEmbedding, ⟨fun _ => e output, fun _ _ _ => rfl⟩⟩, C.queries_relabel _,
    C.length_relabel _, rfl, fun O => ?_⟩
  rw [← outcomeProb_comp_equiv (run C O *ᵥ zeros) _ (e.symm.arrowCongr (.refl Bool))]
  simp only [acceptance, run, QOracleCircuit.op_relabel, zeros, mulVec_ket, onWires_equiv_apply]
  rfl

theorem exists_substituted (D : CircuitAttacker gates X Y) : ∃ D' : CircuitAttacker gates X' Y',
    D'.circuit.queries = answer.queries * D.circuit.queries ∧
    D'.circuit.length ≤ D.circuit.length + answer.length * D.circuit.queries ∧ D'.ancillas = D.ancillas + Fintype.card Spare ∧
    ∀ O O', (D.circuit.queries ≠ 0 → Implements (run answer O') (oracleGate O)) → acceptance D' O' = acceptance D O := by
  obtain ⟨D', queries, length, qubits, same⟩ := exists_numbered (substitute answer D.circuit) (.inl (D.output ()))
  refine ⟨D', queries.trans (queries_substitute _ _), length.trans_le (length_substitute answer D.circuit), ?_,
    fun O O' h => ?_⟩
  · simpa using qubits
  · rw [same, ← sideBySide_zeros, run_substitute answer _ h, acceptance, outcomeProb_eq, outcomeProb_eq,
      Shared.Quantum.sum_sumElim]
    refine sum_congr rfl fun z _ => (sum_eq_single_of_mem (fun _ => false) (mem_univ _) fun v _ ne => ?_).trans ?_
    · simp [sideBySide, zeros, ket_of_ne ne]
    · simp [sideBySide, zeros]

end Substitute

variable [AddCommGroup Y]

/-- The query `x` and the response `y`, beside spare qubits that hold 0. -/
def withSpare (Spare : Type) (x : X) (y : Y) : (Idx X ⊕ Idx Y) ⊕ Spare → Bool :=
  Sum.elim (Sum.elim (toBools x) (toBools y)) fun _ => false

variable (gates) in
/-- One circuit answers a query to `T F` with `calls` calls to `F`. It has at most `size` gates and spare qubits. -/
def Answers (T : (X' → Y') → X → Y) (calls size : ℕ) : Prop :=
  ∃ (Spare : Type) (_ : Fintype Spare) (_ : DecidableEq Spare) (length : ℕ), length + Fintype.card Spare ≤ size ∧
    Takes gates (fun ((F, _) : (X' → Y') × X × Y) => F) calls length
      (fun (_, x, y) => withSpare Spare x y) fun (F, x, y) => withSpare Spare x (y + T F x)

/-- The attacker `D'` has at most `extra` more gates and qubits than `D`, separately and together. -/
structure AtMostMore (D' : CircuitAttacker gates X' Y') (D : CircuitAttacker gates X Y) (extra : ℕ) : Prop where
  length : D'.circuit.length ≤ D.circuit.length + extra
  ancillas : D'.ancillas ≤ D.ancillas + extra
  size : D'.size ≤ D.size + extra

/-- Then an attacker with the oracle `T F` becomes an attacker with the oracle `F`. -/
theorem Answers.simulate [Faithful X] [LinearBits Y] {T : (X' → Y') → X → Y} {calls size : ℕ}
    (h : Answers gates T calls size) (onto : Surjective (toBools : X → _)) (D : CircuitAttacker gates X Y) :
    ∃ D' : CircuitAttacker gates X' Y',
      D'.circuit.queries ≤ calls * D.circuit.queries ∧ AtMostMore D' D (size * D.circuit.queries) ∧
      ∀ F, circuitAccepts D' F = circuitAccepts D (F.map T) := by
  simp only [circuitAccepts_eq]
  by_cases none : D.circuit.queries = 0
  · -- An attacker that makes no query needs no spare qubits.
    obtain ⟨D', queries, small, qubits, same⟩ := exists_substituted (X' := X') (Y' := Y') (Spare := Empty) [] D
    refine ⟨D', by simp [queries], ?_, fun F => F.ex_congr fun _ => same _ _ (absurd none)⟩
    simp only [List.length_nil, zero_mul, Fintype.card_eq_zero] at small qubits
    constructor <;> (try unfold OracleCircuitAlgorithm.size) <;> omega
  obtain ⟨Spare, _, _, length, fits, answer, few, short, correct⟩ := h
  obtain ⟨D', queries, small, qubits, same⟩ := exists_substituted answer D
  refine ⟨D', queries ▸ Nat.mul_le_mul_right _ few, ?_, fun F => F.ex_congr fun f => same _ _ fun _ z => ?_⟩
  · have := Nat.mul_le_mul_right D.circuit.queries ((Nat.add_le_add_right short _).trans fits)
    have := Nat.le_mul_of_pos_right (Fintype.card Spare) (Nat.pos_of_ne_zero none)
    constructor <;> (try unfold OracleCircuitAlgorithm.size) <;> nlinarith
  · obtain ⟨x, hx⟩ := onto (z ∘ Sum.inl)
    obtain ⟨y, hy⟩ := toBools_surjective (z ∘ Sum.inr)
    obtain rfl : z = Sum.elim (toBools x) (toBools y) := by simp [hx, hy]
    calc run answer f *ᵥ inputState _ zeros
        = run answer f *ᵥ ket (withSpare Spare x y) := congrArg _ (sideBySide_ket _ _)
      _ = sideBySide (oracleGate (T f) *ᵥ ket (Sum.elim (toBools x) (toBools y))) zeros := by
          rw [oracleGate_mulVec_toBools]
          exact (correct (f, x, y)).trans (sideBySide_ket _ _).symm
      _ = _ := by
          rw [mulVec_ket]
          rfl

end QuantumLubyRackoff.Reduction
