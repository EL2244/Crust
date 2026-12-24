import Hiding.Proofs.HidesAnyCloser
import Hiding.Proofs.ClosedOwed
import Hiding.Proofs.TameRows
import Hiding.Proofs.LoadTest
/-! All clauses. -/
set_option linter.deprecated false
namespace ByteValidator
theorem hidden_of : Hidden (W := theN) theB :=
  ⟨hides _, seals_of (closes owe_ok fun _ _ _ _ _ _ _ _ => owe_len) goodB_few (fun _ _ h => DeadG.mono _ _ fun p y e =>
    have e := Option.ite_none_right_eq_some.1 e; (if_pos e.1).trans (h p y (not_lt.2 e.1.1) e.2)) fun a T => (TapeTheorems.Law.P_mono _ fun _ => DeadP.dead).trans
      ((deadG_rare a T).trans ((mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg T)).trans_eq (mul_one_div _ _))), tame_of theB rfl rfl rfl (tamePack _), armed⟩
end ByteValidator
#print axioms ByteValidator.hidden_of
