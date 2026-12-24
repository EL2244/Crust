import Vrf.Lattice.Proof.Claims.Setting
import Vrf.Lattice.Proof.Claims.Numbers
/-! # Claims: `digits_centres`, `unclear`, `steady`, `rare`, `numbers`, `noClaim`, `meets`, `valueIsDot` -/
namespace Vrf.Lattice.Claims
theorem all : Digits ∧ Unclear ∧ Steady ∧ Rare ∧ Numbers ∧ NoClaim ∧ Meets ∧ ValueIsDot :=
  ⟨digits_centres, unclear, steady, rare, numbers, noClaim, meets, valueIsDot⟩
end Vrf.Lattice.Claims
