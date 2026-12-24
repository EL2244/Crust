import Vrf.Ring.Proof.InstanceHides
import Vrf.Ring.Proof.BesideCounts
import Vrf.Ring.Proof.Paths.Listed
import Vrf.Vole.Hide.Main
/-! The claims that rest on the hiding theorem of Vrf.Vole. -/
namespace Vrf.Ring
open Vrf.Vole
theorem asconHides : AsconHides := asconHides_of wholeHidesDirect
theorem asconHonest : AsconHonest := asconHonest_of asconExtracts asconHides
theorem codedHides : CodedHides := codedHides_of asconHides
theorem codedHonest : CodedHonest := codedHonest_of asconHides
end Vrf.Ring
