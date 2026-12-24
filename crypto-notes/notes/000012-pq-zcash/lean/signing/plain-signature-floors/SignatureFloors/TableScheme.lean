import SignatureFloors.PolynomialCost
import RedrawFloors.NonVacuityExample
open scoped Classical
namespace PlainSigFloors
theorem tableScheme : TableScheme := by
  intro M _ _ lam qs
  obtain ⟨n, a1, a2, a3⟩ := table_level M lam qs
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, a1.joint le_rfl le_rfl le_rfl, a2, fun B T hT hB => ?_⟩
  rw [← Scheme.adv_early, div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
  exact a3 _ T hT fun k => ((B k).early_ok _ _ _ (hB k) le_rfl).2
end PlainSigFloors
#print axioms PlainSigFloors.tableScheme
