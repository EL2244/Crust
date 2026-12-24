import StatelessSigner.AbstractForgeryBound
/-! The forgery bound with each name bounding the advantages of its algorithms. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
open RandomFunctionGame (Ty)
namespace Setup
variable {t : Ty} {Tw Γ Sig C Mk : Type} (Z : Setup t Tw Γ Sig C)
  [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O] [Fintype t.M]
  [Fintype t.R] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val] [Fintype Tw] [Fintype C] [Inhabited t.Val]
  [Inhabited t.R] [Nonempty t.Seed] [Nonempty t.K] (Y : Skip Z.X)
theorem sum_le_N {f : t.U → ℝ} {b : ℝ} (h : ∀ u, f u ≤ b) : ∑ u, f u ≤ crd t.U * b := by
  simpa using sum_le_card_nsmul univ f b fun u _ => h u
theorem forgery_sum_keys_max (hw : Z.X.w = 3) {Q : ℕ} (hQ : Z.Budget Q) {PRF ITSR TCRs UD PRE DSPR TCRF : ℝ}
    (h : ∀ u, prf Z.B11 (Z.D1 u) ≤ PRF ∧ prf Z.B12 (Z.D2 u) ≤ PRF ∧ prf Z.B9 (Z.D3 u) ≤ PRF ∧
      itsr Z.G (Z.redItsr u) ≤ ITSR ∧ tcr Z.ThS Z.fits (Z.redHit u) ≤ TCRs ∧
      ud Z.Th Z.emb (Z.redUd (Z.play u) Y 1) ≤ UD ∧ ud Z.Th Z.emb (Z.redUd (Z.play u) Y 2) ≤ UD ∧
      pre Z.Th Z.emb (Z.redPre (Z.play u) Y) ≤ PRE ∧ dspr Z.Th Z.emb (Z.redDspr (Z.play u)) ≤ DSPR ∧
      tcr Z.Th Z.domF (Z.redTcrF (Z.play u)) ≤ TCRF) :
    pr Z.Win ≤ cr Z.Htop Z.redCr + crd t.U * (3 * PRF + ITSR + TCRs + 2 * UD + PRE + DSPR + 2 * TCRF) := by
  refine (Z.forgery_sum_keys Y (by omega) hQ).1.trans (add_le_add_right (sum_le_N fun u => ?_) _)
  obtain ⟨a, b, c, d, e, f, g, i, j, k⟩ := h u
  unfold terms; rw [hw, show Ico 1 3 = {1, 2} from rfl, sum_pair (by norm_num)]; linarith
end Setup
end HashSigs.MarkingChances
