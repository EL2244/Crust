import Vrf.Math.Late.Proof.Plants
import Vrf.Math.Late.Proof.Keyed
import Vrf.Math.Late.Proof.Prefixes
/-! # The claims on late cells hold -/
namespace Vrf.Late
theorem engine : Engine := Proof.engine
theorem spoils : Spoils := Proof.spoils
theorem congr : Congr := Proof.congr
theorem plants : Plants := Proof.plants
theorem prefixes : Prefixes := Proof.prefixes
theorem keyed : Keyed := Proof.keyed
theorem overwrite : Overwrite := Proof.overwrite
theorem until' : Until := Proof.until'
end Vrf.Late
