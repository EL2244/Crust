import Vrf.Transparency.Main.AesSystem
import Vrf.Transparency.Main.Hidden
import Vrf.Vole.Hide.Main
/-! Hiding, and Theorems 2 and 4 at ref.py's parameters. -/
namespace Vrf.Transparency
theorem hides : Hiding := hiding_of Vole.wholeHides
theorem conceals : Conceals := conceals_of hides
theorem theorem2Ascon : Theorem2Ascon := theorem2Ascon_of conceals
theorem theorem2Aes : Theorem2Aes := theorem2Aes_of conceals
theorem theorem4Ascon : Theorem4Ascon := theorem4Ascon_of conceals Anchored.theorem4
theorem theorem4ManyAscon : Theorem4ManyAscon := theorem4ManyAscon_of conceals Anchored.theorem4Many
end Vrf.Transparency
