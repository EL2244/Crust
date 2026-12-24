import Vrf.Symmetric.ManyIdeal.Proof.Flawed
import Vrf.Symmetric.ManyIdeal.Witness.Games
import Vrf.Symmetric.ManyIdeal.Witness.Figures
/-! # Many owners on an ideal permutation (designs/d-symmetric/proofs.md, section 4) -/
namespace Vrf.Symmetric.ManyIdeal.Main
theorem listing : Ideal.ListingAny := Ideal.Many.listing Select.tuples
theorem telling : Ideal.TellingAny := Ideal.Many.telling Select.tuples
theorem asconListing : AsconVrf.ListingAny := AsconVrf.listingAny listing
theorem asconTelling : AsconVrf.TellingAny := AsconVrf.tellingAny telling
theorem asconListing128 : AsconVrf.ListingAny128 := Sharp.asconListingAny
theorem asconTelling128 : AsconVrf.TellingAny128 := AsconVrf.tellingAny128 asconTelling
theorem quantumListing128 : AsconVrf.QuantumListing128 := AsconVrf.quantumListing128 asconListing
theorem costs : AsconVrf.Costs := AsconVrf.costs
theorem atAscon : AsconVrf.AtAsconAny := AsconVrf.atAsconAny
theorem short : AsconVrf.ShortAny := AsconVrf.shortAny
theorem flawed : AsconVrf.Flawed := AsconVrf.flawed
theorem unmasked : Ideal.Many.Witness.Unmasked := Ideal.Many.Witness.unmasked
theorem probed : Ideal.Many.Witness.Probed := Ideal.Many.Witness.probed
theorem meets : Ideal.Many.Witness.Meets := Ideal.Many.Witness.meets
theorem turned : Ideal.Many.Witness.Turned := Ideal.Many.Witness.turned
end Vrf.Symmetric.ManyIdeal.Main
