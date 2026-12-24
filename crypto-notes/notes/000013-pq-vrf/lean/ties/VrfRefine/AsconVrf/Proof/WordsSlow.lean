import VrfRefine.AsconVrf.Proof.Words
/-! # The check of the tables at the slow set -/
namespace VrfRefine.AsconVrf.Slow
open Vrf.Vole
set_option maxRecDepth 100000

theorem lift : (tableWords .Slow).checkLift (depths .slow) (mods .slow) := by decide +kernel
theorem tree : (tableWords .Slow).checkTree (depths .slow) (mods .slow) := by decide +kernel
theorem forms : (tableWords .Slow).checkG (depths .slow) := by decide +kernel
theorem weight : (tableWords .Slow).checkWeight (depths .slow) (mods .slow) := by decide +kernel
theorem hold : (tableWords .Slow).Hold (depths .slow) (mods .slow) :=
  Crt.words_hold (fits_mods _) ⟨lift, tree, check_masks, forms, weight⟩
end VrfRefine.AsconVrf.Slow
