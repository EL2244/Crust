import Vrf.Lattice.Proof.Rate.Plain.Table
/-! # The coefficients of c at category 3 -/
namespace Vrf.Lattice.Rate
open Common Vrf.Core Vrf.Math Vrf.Lattice.Exec
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
theorem table_c3 : cat3.tables.c = fc3 := (congrArg Tables.c tables3).symm
theorem weight_c3 : 6.0810661 ≤ band 8 (cWeight cat3) := Numeric.le 41 (by decide +kernel)
theorem meets_c3 : 0.9205 ≤ cMeets cat3 := le_cMeets Walk.fits_sets.2.1 24 (by exact Numeric.le 41 (by decide +kernel)) (by exact Numeric.le 41 (by decide +kernel))
theorem mean_c3 : ex (cIn cat3) (cCost cat3) ≤ 3.3245 := by
  rw [ex_cIn Walk.fits_sets.2.1]; unfold cCost; rw [table_c3]
  exact ratio_le (by norm_num) weight_c3 (by norm_num) (Numeric.le 41 (by decide +kernel))
theorem var_c3 : ex (cIn cat3) (fun a => (cCost cat3 a - 3.3243) ^ 2) ≤ 1 := by
  rw [ex_cIn Walk.fits_sets.2.1]; unfold cCost; rw [table_c3]
  exact ratio_le (by norm_num) weight_c3 (by norm_num) (Numeric.le 41 (by decide +kernel))
theorem tail_c3 : mass (each cat3.T fun _ => cIn cat3) {c | 113 < oddCount c} ≤ 0.0054 :=
  (odd_tail _ _ _ (o := 0.498882) (e := 0.50112)
    (by rw [ex_cIn Walk.fits_sets.2.1]; exact ratio_le (by norm_num) weight_c3 (by norm_num) (Numeric.le 41 (by decide +kernel)))
    (by rw [ex_cIn Walk.fits_sets.2.1]; exact ratio_le (by norm_num) weight_c3 (by norm_num) (Numeric.le 41 (by decide +kernel)))).trans (Numeric.le 204 (by decide +kernel))
end Vrf.Lattice.Rate
