import Validator.ValidatorProofs.EqIface
import Validator.ValidatorProofs.RefGates
namespace ByteValidator
theorem Pr_PC {α : Type} [Fintype α] (E : α → Prop) : Pr E = PolyMultLevels.Pr E := by
  simp only [Pr, mean, PolyMultLevels.Pr, Finset.sum_boole]
theorem eqA : EqA := fun P fw fa T => by
  rw [Pr_PC]
  by_cases h : P.fixedOk fw fa T = true ∧ ¬ P.Agree fw T
  · obtain ⟨x, n⟩ := not_forall.1 h.2
    obtain ⟨w, n⟩ := not_forall.1 n
    exact (PolyMultLevels.Pr_mono fun r s => (Bool.and_eq_true_iff.1 s.1).2).trans (test_few P fw fa T h.1 n)
  · refine (PolyMultLevels.Pr_mono (F := fun _ => False) fun r s => h ⟨(Bool.and_eq_true_iff.1 s.1).1, s.2⟩).trans ?_
    simp only [PolyMultLevels.Pr, Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
end ByteValidator
#print axioms ByteValidator.eqA
