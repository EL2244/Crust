import Vrf.Lattice.Proof.Rate.Plain.Table
/-! # The coefficients of c at category 5 -/
namespace Vrf.Lattice.Rate
open Common Vrf.Core Vrf.Math Vrf.Lattice.Exec
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
theorem table_c5 : cat5.tables.c = fc5 := (congrArg Tables.c tables5).symm
theorem weight_c5 : 5.9620991 ≤ band 8 (cWeight cat5) := Numeric.le 41 (by decide +kernel)
theorem meets_c5 : 0.9193 ≤ cMeets cat5 := le_cMeets Walk.fits_sets.2.2.1 24 (by exact Numeric.le 41 (by decide +kernel)) (by exact Numeric.le 41 (by decide +kernel))
theorem mean_c5 : ex (cIn cat5) (cCost cat5) ≤ 3.2968 := by
  rw [ex_cIn Walk.fits_sets.2.2.1]; unfold cCost; rw [table_c5]
  exact ratio_le (by norm_num) weight_c5 (by norm_num) (Numeric.le 41 (by decide +kernel))
theorem var_c5 : ex (cIn cat5) (fun a => (cCost cat5 a - 3.2967) ^ 2) ≤ 1.007 := by
  rw [ex_cIn Walk.fits_sets.2.2.1]; unfold cCost; rw [table_c5]
  exact ratio_le (by norm_num) weight_c5 (by norm_num) (Numeric.le 41 (by decide +kernel))
theorem tail_c5 : mass (each cat5.T fun _ => cIn cat5) {c | 148 < oddCount c} ≤ 0.0048 :=
  (odd_tail _ _ _ (o := 0.498913) (e := 0.501088)
    (by rw [ex_cIn Walk.fits_sets.2.2.1]; exact ratio_le (by norm_num) weight_c5 (by norm_num) (Numeric.le 41 (by decide +kernel)))
    (by rw [ex_cIn Walk.fits_sets.2.2.1]; exact ratio_le (by norm_num) weight_c5 (by norm_num) (Numeric.le 41 (by decide +kernel)))).trans (Numeric.le 204 (by decide +kernel))
end Vrf.Lattice.Rate
