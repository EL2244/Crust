import VrfRefine.AsconVrf.Proof.Words
/-! # The check of the tables at the recommended set -/
namespace VrfRefine.AsconVrf.Recommended
open Vrf.Vole
set_option maxRecDepth 100000

theorem lift : (tableWords .Recommended).checkLift (depths .recommended) (mods .recommended) := by decide +kernel
theorem tree : (tableWords .Recommended).checkTree (depths .recommended) (mods .recommended) := by decide +kernel
theorem forms : (tableWords .Recommended).checkG (depths .recommended) := by decide +kernel
theorem weight : (tableWords .Recommended).checkWeight (depths .recommended) (mods .recommended) := by decide +kernel
theorem hold : (tableWords .Recommended).Hold (depths .recommended) (mods .recommended) :=
  Crt.words_hold (fits_mods _) ⟨lift, tree, check_masks, forms, weight⟩
end VrfRefine.AsconVrf.Recommended
