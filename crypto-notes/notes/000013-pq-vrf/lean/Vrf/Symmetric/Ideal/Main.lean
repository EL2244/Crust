import Vrf.Symmetric.Ideal.Proof.Tie
import Vrf.Symmetric.Ideal.Proof.Thin
import Vrf.Symmetric.Ideal.Proof.Short
import Vrf.Symmetric.Ideal.Witness.Games
import Vrf.Select.Main
/-! # Keyed permutations with a public key, for an ideal permutation (designs/d-symmetric/proofs.md, section 4) -/
namespace Vrf.Symmetric.Ideal.Main
theorem listing : Listing := Ideal.listing Select.tuples
theorem telling : Telling := Ideal.telling Select.tuples
theorem asconListing : AsconVrf.Listing := AsconVrf.listing Select.tuples
theorem asconTelling : AsconVrf.Telling := AsconVrf.telling Select.tuples
theorem asconTelling128 : AsconVrf.Telling128 := AsconVrf.telling128 asconTelling
theorem thin : AsconVrf.Thin := AsconVrf.thin
theorem atAscon : AsconVrf.AtAscon := AsconVrf.atAscon
theorem short : AsconVrf.Short := AsconVrf.short_holds
theorem unmasked : Witness.Unmasked := Witness.unmasked
theorem probed : Witness.Probed := Witness.probed
theorem timed : Witness.Timed := Witness.timed
theorem meets : Witness.Meets := Witness.meets
end Vrf.Symmetric.Ideal.Main
