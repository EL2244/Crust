import ShannonKEM.GeneralForm.Failures
/-! What the circuits need of a message code and its decoder. -/
noncomputable section
namespace ShannonKEM.Scheme
open Classical Sum Transform

/-- The first message of the list that fits the tag, or else its first message. -/
def firstFit {lm : ℕ} (l : List (Fin lm → Bit)) (fits : (Fin lm → Bit) → Prop) : Fin lm → Bit :=
  (l.find? fun μ => fits μ).getD (l.headD fun _ => 0)

variable (R : Parameters) [Coding]

/-- The slot numbers are in range, and a circuit of `e` gates computes them. -/
def Parameters.Writes (e : ℕ) : Prop :=
  (∀ g μ j, Coding.slot R g μ j < R.slots) ∧
    ∃ M : Program Empty Empty (Fin R.lb × Fin 21)
    (Fin (R.maskBlocks - R.slots) × Fin 1088 ⊕ Fin R.lm), IsCircuit M ∧ M.cost 1 ≤ e ∧
  ∀ g μ m p, M.run id (Sum.elim (fun p => g p.1 p.2) μ) m p = 1 ↔ (Coding.slot R g μ p.1).testBit p.2

omit [Coding] in

/-- Every choice of slots and candidates, with the rule `firstFit`, is part of a `Coding`. -/
def Parameters.Open : Prop :=
  ∀ slot list, ∃ C : Coding, C.slot R = slot ∧ C.list R = list ∧ ∀ T g y,
    C.take R T g y = firstFit (list T g y)

end ShannonKEM.Scheme
