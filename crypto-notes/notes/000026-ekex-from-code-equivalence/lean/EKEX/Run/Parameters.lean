import EKEX.Run.Model
import EKEX.Definitions.Parameters

/-! # The parameters of eKEX are in the range of the proof -/

namespace EKEX

theorem eKEX_valid : eKEX.Valid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel, by decide, by decide +kernel, by decide, by decide, fun _ => rfl⟩

end EKEX
