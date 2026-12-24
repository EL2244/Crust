import Vrf.Lattice.Proof.Rate.Plain.Table
/-! # The table and the bound of z at category 3 -/
namespace Vrf.Lattice.Rate
open Common Vrf.Core Vrf.Math Vrf.Lattice.Exec
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
theorem weight_z3 : 117.2501375 ≤ band cat3.Z (zWeight cat3) := Numeric.le 31 (by decide +kernel)
theorem table_z3 : cat3.tables.z = fz3 := (congrArg Tables.z tables3).symm
theorem meets_z3 : 0.9994 ≤ zMeets cat3 :=
  le_zMeets (b₁ := 0.99999946) Walk.fits_sets.2.1 (by norm_num) (Numeric.le 41 (by decide +kernel)) (by exact Numeric.le 31 (by decide +kernel))
end Vrf.Lattice.Rate
