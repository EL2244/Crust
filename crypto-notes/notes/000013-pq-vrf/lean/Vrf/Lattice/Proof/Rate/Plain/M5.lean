import Vrf.Lattice.Proof.Rate.Plain.Z5
/-! # The cost of a coefficient of z at category 5 -/
namespace Vrf.Lattice.Rate
open Common Vrf.Core Vrf.Math Vrf.Lattice.Exec
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
theorem mean_z5 : ex (zIn cat5) (zCost cat5) ≤ 7.4683 := by
  rw [ex_zIn Walk.fits_sets.2.2.1]; unfold zCost; rw [table_z5]
  exact ratio_le (by norm_num) weight_z5 (by norm_num) (Numeric.le 31 (by decide +kernel))
theorem var_z5 : ex (zIn cat5) (fun a => (zCost cat5 a - 7.4682) ^ 2) ≤ 1.023 := by
  rw [ex_zIn Walk.fits_sets.2.2.1]; unfold zCost; rw [table_z5]
  exact ratio_le (by norm_num) weight_z5 (by norm_num) (Numeric.le 31 (by decide +kernel))
end Vrf.Lattice.Rate
