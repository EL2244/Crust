import VrfRefine.AsconRing.Statement.Constants
/-! The values of the constants. -/
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Result ascon_ring_vrf
theorem constants : Constants := by
  refine ⟨by simp [global_simps], by simp [global_simps], by simp [global_simps], by simp [global_simps], ?_, fun _ => rfl⟩
  unfold params.COIN_BYTES params.MASKS params.POLYNOMIAL_MASKS params.DEGREE params.LINE_CHECKS; step*
end VrfRefine.AsconRing
