import Vrf.Lattice.Proof.Rate.Plain.Z3
/-! # The cost of a coefficient of z at category 3 -/
namespace Vrf.Lattice.Rate
open Common Vrf.Core Vrf.Math Vrf.Lattice.Exec
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
theorem mean_z3 : ex (zIn cat3) (zCost cat3) ≤ 7.5977 := by
  rw [ex_zIn Walk.fits_sets.2.1]; unfold zCost; rw [table_z3]
  exact ratio_le (by norm_num) weight_z3 (by norm_num) (Numeric.le 31 (by decide +kernel))
theorem var_z3 : ex (zIn cat3) (fun a => (zCost cat3 a - 7.5975) ^ 2) ≤ 1.023 := by
  rw [ex_zIn Walk.fits_sets.2.1]; unfold zCost; rw [table_z3]
  exact ratio_le (by norm_num) weight_z3 (by norm_num) (Numeric.le 31 (by decide +kernel))
end Vrf.Lattice.Rate
