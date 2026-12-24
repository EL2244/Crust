import VrfRefine.AsconVrf.Proof.Words
/-! # The check of the tables at the fast set -/
namespace VrfRefine.AsconVrf.Fast
open Vrf.Vole
set_option maxRecDepth 100000

theorem lift : (tableWords .Fast).checkLift (depths .fast) (mods .fast) := by decide +kernel
theorem tree : (tableWords .Fast).checkTree (depths .fast) (mods .fast) := by decide +kernel
theorem forms : (tableWords .Fast).checkG (depths .fast) := by decide +kernel
theorem weight : (tableWords .Fast).checkWeight (depths .fast) (mods .fast) := by decide +kernel
theorem hold : (tableWords .Fast).Hold (depths .fast) (mods .fast) :=
  Crt.words_hold (fits_mods _) ⟨lift, tree, check_masks, forms, weight⟩
end VrfRefine.AsconVrf.Fast
