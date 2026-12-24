import Vrf.Math.Keccak.Standard
/-! A round without its constant is not that of FIPS 202. -/
namespace Vrf.Keccak.Witness
open Standards.Fips202
theorem no_iota : ∃ A, toStateArray (string (chi (piStep (rhoStep (theta A))))) ≠ Rnd (toStateArray (string A)) (0 : ℕ) := ⟨0, fun h => by
  rw [← (standard.2 0).1 0 (by decide)] at h
  have := standard.1.1 (by simpa only [toBitString_toStateArray] using congrArg toBitString h)
  exact absurd (congrFun (congrFun (congrFun this 0) 0) 0) (by decide +kernel)⟩
end Vrf.Keccak.Witness
