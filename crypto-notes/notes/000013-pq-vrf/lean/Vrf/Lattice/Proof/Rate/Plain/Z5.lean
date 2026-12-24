import Vrf.Lattice.Proof.Rate.Plain.Table
/-! # The table and the bound of z at category 5 -/
namespace Vrf.Lattice.Rate
open Common Vrf.Core Vrf.Math Vrf.Lattice.Exec
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
theorem weight_z5 : 107.2297387 ≤ band cat5.Z (zWeight cat5) := Numeric.le 31 (by decide +kernel)
theorem table_z5 : cat5.tables.z = fz5 := (congrArg Tables.z tables5).symm
theorem meets_z5 : 0.9991 ≤ zMeets cat5 :=
  le_zMeets (b₁ := 0.99999946) Walk.fits_sets.2.2.1 (by norm_num) (Numeric.le 41 (by decide +kernel)) (by exact Numeric.le 31 (by decide +kernel))
end Vrf.Lattice.Rate
