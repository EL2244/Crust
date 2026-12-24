import Vrf.Lattice.Proof.Rate.Plain.Table
/-! # The table and the bound of z at category 1 -/
namespace Vrf.Lattice.Rate
open Common Vrf.Core Vrf.Math Vrf.Lattice.Exec
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
theorem weight_z1 : 95.4495071 ≤ band cat1.Z (zWeight cat1) := Numeric.le 31 (by decide +kernel)
theorem table_z1 : cat1.tables.z = fz1 := (congrArg Tables.z tables1).symm
theorem meets_z1 : 0.9995 ≤ zMeets cat1 :=
  le_zMeets (b₁ := 0.99999943) Walk.fits_sets.1 (by norm_num) (Numeric.le 41 (by decide +kernel)) (by exact Numeric.le 31 (by decide +kernel))
end Vrf.Lattice.Rate
