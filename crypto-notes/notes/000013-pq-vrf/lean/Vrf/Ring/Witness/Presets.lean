import Vrf.Vole.Gadget.Main
/-! The tables of the residue masks are exact at the further presets of the page: the fast preset and the larger seed tree.
The preset of 11 groups is in Vrf.Vole.Gadget. -/
namespace Vrf.Ring.Witness
open Vrf.Vole.Crt
theorem presets : (even 17 126).Exact ∧ (even 9 126).Exact :=
  ⟨exact_ofDepths (by decide +kernel), exact_ofDepths (by decide +kernel)⟩
end Vrf.Ring.Witness
