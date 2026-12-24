import Validator.ValidatorProofs.Join
import Validator.ValidatorProofs.Few
import Validator.ValidatorProofs.Glue
import Validator.ValidatorProofs.Led
import Validator.ValidatorProofs.Apart
import Validator.ValidatorProofs.Seals
import Validator.ValidatorProofs.FrontTop
import Validator.ValidatorProofs.RefEquation
import Validator.ValidatorProofs.RefStrings
import Validator.ValidatorProofs.Leaf
import Validator.ValidatorProofs.Top
/-! The theorem. -/
namespace ByteValidator
theorem supply_of {X : Type} (M : Mods X) (h : ∀ c fl, Pr (fun r => M.ok c fl r ∧ ¬ ∃ L : LeafI M c fl, L.Sealed) ≤ 1 / 2 ^ 120) :
    Supply (mkV M) ∧ Level (mkV M) :=
  have : Bounds (mkV M) := join ledger fun c fl => le_trans ((mean_eq _ inferInstance _).trans_le ((TapeTheorems.Law.P_mono _ fun r e =>
    Classical.not_imp.1 fun x => (glue ledgerV_ok M c fl r x).elim e.false).trans_eq (mean_eq _ _ _).symm)) (h c fl)
  ⟨⟨apart, few M, brief M, backed M, this⟩, level this⟩
theorem supply : Supply theV ∧ Level theV := supply_of theM (sound back_safe SealFront.front_ok SealFront.groups_ok eqA eqB leafV)
end ByteValidator
#print axioms ByteValidator.supply
