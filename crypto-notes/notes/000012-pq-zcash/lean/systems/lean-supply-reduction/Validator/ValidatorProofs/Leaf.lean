import Validator.ValidatorProofs.LeafIface
import Validator.ValidatorProofs.LeafKeepTest
import Validator.ValidatorProofs.LeafDecode
import Validator.ValidatorProofs.WordChecks
import Validator.ValidatorProofs.Rows
/-! The leaf, joined. -/
namespace ByteValidator
theorem leafV : LeafV := fun _ _ _ e ok cen nO N _ => have k := Tables.ok_of _ ok
  ⟨leafI k rows cen nO (e ▸ Tables.keepOk k), rfl, fun i _ o => ⟨Tables.low' o, fun b a l => Tables.chk k N i b a (by omega),
    fun q h _ _ _ c => by simpa [Item.pl, Item.oct] using Tables.keep_of k o h c⟩⟩
end ByteValidator
#print axioms ByteValidator.leafV
