import Superlinear.Wires.History

/-! # A test of the classical wires

`WiresAddNothing` shows that the sum in `WiredCircuit.prob` is right for Boolean circuits and for circuits whose inner
wires are quantum. Here is the case between them: a wire is measured in mid-circuit, with a random outcome, and may then
be read twice. -/

noncomputable section
namespace Superlinear.Sanity
open Shared.Quantum Wires Matrix Finset

variable {Φ Ψ : Op (Fin 2 → Bool) → Op (Fin 2 → Bool)} (hΦ : IsChannel Φ) (hΨ : IsChannel Ψ) (r : Fin 2 → Fin 2)

/-- The gate `Φ` reads the two inputs, and the gate `Ψ` reads its outputs `r 0` and `r 1`. All wires are classical. -/
@[reducible] def twoGates : WiredCircuit (Fin 2) (Fin 2) where
  size := 2
  adviceQubits := 0
  advice := dyad (fun _ => false) fun _ => false
  reads := ![.input, .gate 0 ∘ r]
  channel := ![Φ, Ψ]
  output := .gate 1
  IsClassical _ := True
  isDensity := (isState_ket _).isDensity
  isChannel := Fin.forall_fin_two.2 ⟨hΦ, hΨ⟩
  reads_earlier := Fin.forall_fin_two.2 ⟨nofun, fun _ _ _ same => by cases same; decide⟩
  reads_once _ _ _ _ _ quantum := (quantum trivial).elim
  input_classical _ := trivial
  constant_classical _ := trivial
  output_classical _ := trivial

/-- The outcome `b` has the probability that Born's rule gives it, and `Ψ` gets fresh copies of its bits. -/
theorem classical_wires_are_measured (x : Fin 2 → Bool) (E : (Fin 2 → Bool) → Prop) :
    (twoGates hΦ hΨ r).prob x E = expectation (proj E) (∑ b, Φ (dyad x x) b b • Ψ (dyad (b ∘ r) (b ∘ r))) := by
  classical
  let wires (outcomes : (Fin 2 → Bool) × (Fin 2 → Bool)) : QWire (Fin 2) 0 2 → Bool
    | .input i => x i
    | .constant b => b
    | .advice _ => false
    | .gate g j => ![outcomes.2, outcomes.1] g j
  have agree (y z) : (twoGates hΦ hΨ r).Agree y z ↔ y = z :=
    ⟨fun h => funext fun w => h w (.inl trivial), fun same _ _ => congrFun same _⟩
  calc _ = (∑ y, if E (y ∘ .gate 1) then (twoGates hΦ hΨ r).history x 2 y y else 0).re := by
        rw [WiredCircuit.prob_eq_sum_history]
        refine congrArg _ (sum_congr rfl fun y _ => ?_)
        by_cases happens : E (y ∘ .gate 1) <;> simp [agree, happens]
    _ = (∑ c, ∑ b, if E c then Φ (dyad x x) b b * Ψ (dyad (b ∘ r) (b ∘ r)) c c else 0).re := by
        rw [← Fintype.sum_prod_type']
        refine congrArg _ (Fintype.sum_of_injective wires (fun _ _ same =>
          Prod.ext (congrArg (· ∘ QWire.gate 1) same) (congrArg (· ∘ QWire.gate 0) same)) _ _ ?_ ?_).symm
        · refine fun y other => ite_eq_right_iff.2 fun _ => mul_eq_zero_of_left (ite_eq_right fun given => other ?_) _
          refine ⟨(y ∘ .gate 1, y ∘ .gate 0), funext ?_⟩
          rintro (i | b | j | ⟨g, j⟩)
          exacts [(congrFun given.1.1 i).symm, (congrFun given.1.2 b).symm, j.elim0, by fin_cases g <;> rfl]
        · refine fun (c, b) => if_congr Iff.rfl ?_ rfl
          have blank : (twoGates hΦ hΨ r).advice (wires (c, b) ∘ .advice) (wires (c, b) ∘ .advice) = 1 :=
            (dyad_apply ..).trans (ite_eq_left ⟨rfl, rfl⟩)
          rw [WiredCircuit.history, of_apply, ite_eq_left ⟨⟨rfl, rfl⟩, rfl, rfl⟩, blank, one_mul, Fin.prod_univ_two]
          rfl
    _ = _ := by simp [expectation, Matrix.trace, proj, Matrix.sum_apply]

end Superlinear.Sanity
