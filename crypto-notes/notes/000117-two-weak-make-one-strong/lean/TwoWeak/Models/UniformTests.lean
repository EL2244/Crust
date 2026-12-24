import TwoWeak.Circuits.Tests
import TwoWeak.Definitions.Families
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Efficient
import Shared.Quantum.Circuits.GateSets
import Shared.Quantum.Circuits.Uniform

/-!
# A uniform distinguisher is a non-uniform one

Its standard gates are products of two-qubit gates, and a reversible circuit takes the place of the machine that reads its
measurement.
-/

noncomputable section
namespace TwoWeak
open Complexity Cryptography Function Matrix Shared Shared.Quantum
variable {Name G ι : Type} [Fintype ι] [DecidableEq ι] {A : Access Name G}

namespace Models

theorem oracleImplementable_codeOp (A : Access Name G) (q : ℕ) : ∀ code : List ((ℕ ⊕ Name) × List ℕ),
    OracleImplementable (gatesOn 2) A.oracle (fun g => codeOp (Sum.elim numberedGate fun a => ⟨A.arity a, A.oracle g a⟩) q code)
      (19 * code.length) code.length 0
  | [] => .const (.one (d := 0))
  | (name, wires) :: code => by
    refine (oracleImplementable_codeOp A q code).mul (s' := 19) (q' := 1) (a' := 0) ?_
    have idle : OracleImplementable (gatesOn 2) A.oracle (fun _ => (1 : Op (Block q))) 19 1 0 :=
      .mono (.const (.one (d := 0))) le_rfl zero_le_one le_rfl
    obtain k | a := name
    · obtain e | ⟨w, e⟩ := gateAt_cases q (numberedGate k) wires
      · exact idle.congr fun _ => e.symm
      · exact ((OracleImplementable.const ((Implementable.gate (numberedGate_mem k) w).translate
          expresses_standardGates_gatesOn_two)).mono le_rfl zero_le_one le_rfl).congr fun _ => e.symm
    · by_cases placed : ∃ w : Fin (A.arity a) ↪ Fin q, wires = List.ofFn fun i => (w i).val
      · obtain ⟨w, rfl⟩ := placed
        exact ((OracleImplementable.query a w).mono (by omega) le_rfl le_rfl).congr fun g => (gateAt_ofFn ⟨_, A.oracle g a⟩ w).symm
      · exact idle.congr fun _ => Eq.symm (dite_eq_right placed)

/-- A distinguisher may measure all its qubits and give the outcome to a classical circuit. -/
theorem isTest_of_hasCirc {U : G → Op (ι → Bool)} {s t Q : ℕ} (run : OracleImplementable (gatesOn 2) A.oracle U s Q 0)
    {verdict : (ι → Bool) → Unit → Bool} (easy : HasCirc verdict t) :
    A.IsTest (s + 153 * t + Fintype.card ι + 20) Q fun g => outcomeProb (U g *ᵥ zeros) (verdict · () = true) := by
  obtain ⟨C, size, few, applies⟩ := (OracleImplementable.const ((implementable_xorOracle toffoliHadamard_subset_standardGates
    easy).translate expresses_standardGates_gatesOn_two)).mul (run.onWires Embedding.inl)
  refine (congrArg _ (funext fun g => ?_)).mp <|
    Access.isTest_circuit C isState_zeros (.inl (.inr ())) (by simp at size ⊢; omega) (by omega)
  rw [← sideBySide_zeros, (applies g).mulVec_eq]
  refine (outcomeProb_sideBySide_left _ isState_zeros fun z : ι ⊕ Unit → Bool => z (.inr ()) = true).trans ?_
  rw [← sideBySide_zeros, ← mulVec_mulVec, onWires_inl_sideBySide, outcomeProb_xorOracle]

end Models

variable [Coded Name] {G : ℕ → Type} {A : ∀ κ, Access Name (G κ)} {p : ∀ κ, G κ → ℝ} {setting : Setting}

theorem IsEfficientTest.nonUniform (h : IsEfficientTest A setting p) : IsEfficientTest A .nonUniform p := by
  obtain _ | _ := setting
  case nonUniform => exact h
  obtain ⟨⟨qubits, code, output⟩, ⟨hq : PolyTime qubits, hc : PolyTime code,
    ho : PolyTime fun p : ℕ × List Bool => output p.1 p.2⟩, accepts⟩ := h
  have time := hq.ptime
  obtain ⟨c, easy⟩ := PolyTime.hasCirc (f := fun κ (z : Block (qubits κ)) (_ : Unit) => output κ (List.ofFn z)) (by polytime)
  refine ⟨fun κ => 19 * (code κ).length + 153 * poly c κ + qubits κ + 20,
    polyBounded_of_pbound (PolyTime.ptime (by polytime)).pbound, fun κ => ?_⟩
  rw [funext (accepts κ)]
  exact (Models.isTest_of_hasCirc (Models.oracleImplementable_codeOp (A κ) _ (code κ)) (easy κ)).mono (by simp)
    (by dsimp only; omega)

/-- A uniform distinguisher is efficient in both settings. -/
theorem IsEfficientTest.of_uniform (h : IsEfficientTest A .uniform p) : ∀ setting, IsEfficientTest A setting p
  | .uniform => h
  | .nonUniform => h.nonUniform

end TwoWeak
