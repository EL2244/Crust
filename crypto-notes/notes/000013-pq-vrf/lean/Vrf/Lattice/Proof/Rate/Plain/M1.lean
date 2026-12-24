import Vrf.Lattice.Proof.Rate.Plain.Z1
/-! # The cost of a coefficient of z at category 1 -/
namespace Vrf.Lattice.Rate
open Common Vrf.Core Vrf.Math Vrf.Lattice.Exec
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
theorem mean_z1 : ex (zIn cat1) (zCost cat1) ≤ 7.3 := by
  rw [ex_zIn Walk.fits_sets.1]; unfold zCost; rw [table_z1]
  exact ratio_le (by norm_num) weight_z1 (by norm_num) (Numeric.le 31 (by decide +kernel))
theorem var_z1 : ex (zIn cat1) (fun a => (zCost cat1 a - 7.2999) ^ 2) ≤ 1.022 := by
  rw [ex_zIn Walk.fits_sets.1]; unfold zCost; rw [table_z1]
  exact ratio_le (by norm_num) weight_z1 (by norm_num) (Numeric.le 31 (by decide +kernel))
end Vrf.Lattice.Rate
