import RecursiveVerifier.WideVerifier
import RecursiveVerifier.EvaluatorTables
/-! The two wide shapes meet 2^-132 on proved counts; the carry block's lists. -/
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerField
instance (n : Ln) (e) : Decidable (n.ok e) := by unfold Ln.ok Ln.okC; infer_instance
instance chain.dec (s : Shp) : ∀ r n, Decidable (chain s r n)
  | [], _ => by unfold chain; infer_instance
  | n' :: r, _ => by unfold chain; have := chain.dec s r n'; infer_instance
theorem wide_ok : swW.ok ∧ swD.ok := by
  simp only [Shw.ok, Shp.qk, Nat.choose_eq_descFactorial_div_factorial]; and_intros <;> decide +kernel
def sw (i : Fin 2) : Shw := ![swW, swD] i
/-- the carry block's lists: slots 3-5 of the block bytes, in gate order -/
def kw (k : ByteArray) (q r : ℕ) : List ℕ := if q < 3 ∧ r < 16384 ∧ r / 128 % 8 < 6 then ProductDecider.kr k (q + 3) (r % 64 * 256 + r / 64) else []
theorem kw_eq {k q r} (h : q < 3 ∧ r < 16384 ∧ r / 128 % 8 < 6) : kw k q r = LedgerRules.BackendDecider.kl k (LedgerRules.BackendDecider.ko k)[q + 3]! r := by
  rw [kw, if_pos h, ProductDecider.kr, if_pos (by omega), ProductDecider.pm, if_neg (by omega)]; congr 1; omega
/-- both wide shapes, on the block bytes -/
theorem sw_rows [Fintype HiddenFolds.Cl] {k} (h : ProductDecider.kOk k = true) (y) {G} (hG : ∀ x q r, ∀ e ∈ G x q r, e.1 + 256 * (sw y).s.zb < 2 ^ ((sw y).s.nb + 8)) : ((sw y).VL (kw k) G).Safe (1 / 2 ^ 132) ((sw y).Dec (kw k) G) [] :=
  Shw.sound_rows (by fin_cases y; exacts [wide_ok.1, wide_ok.2]) (fun q r c m => by unfold kw at m; split at m; exacts [ProductDecider.hk h _ _ c m, nomatch m]) (fun _ _ _ => if_neg (by omega)) hG
#print axioms sw_rows
end RecursiveVerifier
