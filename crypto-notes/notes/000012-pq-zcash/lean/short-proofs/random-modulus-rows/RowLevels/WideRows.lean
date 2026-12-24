import LayoutProtocol.WideRows
/-! Further rows over F_(2^32). In rowsLong ℓ = 110,592 and ε' = 2^(-117.1) rounded down, 2^(-117). -/
namespace RandModGeneral
open ClaimLayer
set_option maxRecDepth 100000
def rowsLong : List Row := [
  ⟨4, 1619, 256, 30, 8412, 1305, 697, 7826848, 119500, 116000, 111500, 110592, 19⟩,
  ⟨8, 1615, 256, 41, 16791, 1892, 1010, 8388608, 119500, 116000, 111500, 110592, 19⟩]
theorem GeneralFormProofs.rowsLong_hold : ∀ r ∈ rowsLong, r.Holds32 := fun r hr =>
  ClaimLayer.LayerProofs.check32_sound (List.all_eq_true.1 (by decide +kernel : rowsLong.all ClaimLayer.LayerProofs.check32) r hr)
/-- The row that the prototype of the wallet proof runs on 2^17 points. -/
def rowBuilt : Row := ⟨4, 1620, 256, 29, 9123, 1272, 680, 8388608, 119500, 116000, 111500, 131072, 19⟩
theorem GeneralFormProofs.rowBuilt_holds : rowBuilt.Holds32 := ClaimLayer.LayerProofs.check32_sound (by decide +kernel)
/-- The checker refuses the first row of rowsWide at the prototype's k_0, so that row does not stand for rowBuilt. -/
theorem GeneralFormProofs.rowBuilt_control :
    ClaimLayer.LayerProofs.check32 { rowBuilt with ρ := 1271, s := 679 } = false := by decide +kernel
end RandModGeneral
#print axioms RandModGeneral.GeneralFormProofs.rowBuilt_control
