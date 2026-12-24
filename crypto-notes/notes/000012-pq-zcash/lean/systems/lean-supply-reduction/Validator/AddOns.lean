import Validator.Main
import Validator.ValidatorProofs.Real
/-! The add-ons. -/
theorem ByteValidator.extra : ByteValidator.Reals ByteValidator.theV ∧ ByteValidator.Given ByteValidator.theV ∧ ByteValidator.Calls ByteValidator.theV := ⟨ByteValidator.reals _, ByteValidator.given _, ByteValidator.calls ByteValidator.apart (ByteValidator.reals _)⟩
#print axioms ByteValidator.extra
