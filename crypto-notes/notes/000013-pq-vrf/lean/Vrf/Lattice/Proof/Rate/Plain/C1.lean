import Vrf.Lattice.Proof.Rate.Plain.Table
/-! # The coefficients of c at category 1 -/
namespace Vrf.Lattice.Rate
open Common Vrf.Core Vrf.Math Vrf.Lattice.Exec
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
theorem table_c1 : cat1.tables.c = fc1 := (congrArg Tables.c tables1).symm
theorem weight_c1 : 6.2652655 ≤ band 8 (cWeight cat1) := Numeric.le 41 (by decide +kernel)
theorem meets_c1 : 0.9196 ≤ cMeets cat1 := le_cMeets Walk.fits_sets.1 24 (by exact Numeric.le 41 (by decide +kernel)) (by exact Numeric.le 41 (by decide +kernel))
theorem mean_c1 : ex (cIn cat1) (cCost cat1) ≤ 3.3685 := by
  rw [ex_cIn Walk.fits_sets.1]; unfold cCost; rw [table_c1]
  exact ratio_le (by norm_num) weight_c1 (by norm_num) (Numeric.le 41 (by decide +kernel))
theorem var_c1 : ex (cIn cat1) (fun a => (cCost cat1 a - 3.3684) ^ 2) ≤ 0.986 := by
  rw [ex_cIn Walk.fits_sets.1]; unfold cCost; rw [table_c1]
  exact ratio_le (by norm_num) weight_c1 (by norm_num) (Numeric.le 41 (by decide +kernel))
theorem tail_c1 : mass (each cat1.T fun _ => cIn cat1) {c | 78 < oddCount c} ≤ 0.0046 :=
  (odd_tail _ _ _ (o := 0.497845) (e := 0.502156)
    (by rw [ex_cIn Walk.fits_sets.1]; exact ratio_le (by norm_num) weight_c1 (by norm_num) (Numeric.le 41 (by decide +kernel)))
    (by rw [ex_cIn Walk.fits_sets.1]; exact ratio_le (by norm_num) weight_c1 (by norm_num) (Numeric.le 41 (by decide +kernel)))).trans (Numeric.le 204 (by decide +kernel))
end Vrf.Lattice.Rate
