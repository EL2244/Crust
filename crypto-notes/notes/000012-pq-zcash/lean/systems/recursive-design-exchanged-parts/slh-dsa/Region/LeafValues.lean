import Region.LeafTest
import Region.EvaluatorTable
import Region.TwoTableFold
import RecursiveVerifier.NativeCheckRun
/-! The evaluator gives the true v3. -/
namespace RecursiveGate.RootCheck
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.ProductDecider Finset
open LedgerRules.BackendDecider (F Fs)
variable {d : ByteArray} (h : RegionReader.wf d = true) {G t w s : Fs} (lw : w.size = 8) (l : s.size = 64) {S : Shp} {mb Mg} {a : F}
theorem eq_le (A : Fs) {n} (l : A.size ≤ n) : (eqF A).size ≤ 2 ^ n := by rw [eqF_eq, eq_size]; exact Nat.pow_le_pow_right two_pos l
include h lw l
theorem v3F_eq : φ (v3F d a G t w s) = (RegionReader.fx d ({ S.fr mb with Mg := Mg } : Fr FF HiddenFolds.Cl)).V3 ((ls G).headD 0) (φ a) (ls t) (ls w) (ls G).tail fun i => φ s[i]! := by
  rw [← Fx.w3_ip (g := RegionReader.nw d) _ (by rwa [ls_len]) le_rfl, v3F, RegionReader.val2_eq h (g := RegionReader.nw d) (z := eq_le _ (by simp [RegionReader.nw])) (a := l.le) (b := eq_le _ (by simp; omega))]
  refine sum_congr rfl fun i _ => congrArg (· * _) ?_
  have c : ∀ q : ℕ, φ (#[a, a * a, 1] : Fs)[q]! = [φ a, φ a ^ 2, 1].getD q 0 := fun q => by rw [← ls_get]; simp [ls, φ_mul, φ_1, pow_two]
  simp only [Fx.w3, wz, RecursiveVerifier.t6, t4, eqF_eq, φ_eq, ls_ext, c, Nat.add_sub_cancel_left, List.drop_one, List.drop_zero, Nat.sub_zero]
  rw [lagv, φ_tab, trunc, if_pos (by omega), φ_lag S mb _ (by omega), ← ls_get, List.headD_eq_getD]; rfl
#print axioms v3F_eq
end RecursiveGate.RootCheck
