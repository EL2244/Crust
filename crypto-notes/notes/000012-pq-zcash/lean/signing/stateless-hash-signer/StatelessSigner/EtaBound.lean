import StatelessSigner.SetupValueBounds
import StatelessSigner.NamedAdvantages
/-! The bound on η, and win_bound in closed form. η is the chance of HitT. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.MarkingChances.Setup
open RandomFunctionGame (Ty)
variable {t : Ty} {Tw Γ Sig C Raw N : Type} (Z : Setup t Tw Γ Sig C)
  [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O] [Fintype t.M]
  [Fintype t.R] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val] [Fintype Tw] [Fintype C] [Inhabited t.Val]
  [Inhabited t.R] [Nonempty t.Seed] [Nonempty t.K] [Fintype Raw] [Nonempty Raw]
def H1 (u : t.U) (c : Co t C) (k : t.K × t.K × t.P) : Prop := Z.Hit u c (Z.mat1 k)
theorem hit_chance (cut : t.Val → N) {wf} (hw : Z.Wf wf) : pr Z.HitT ≤
    ∑ u, (prf Z.B11 (Z.H1 u) + tcrW Z.ThS cut (fun τ M => Z.fits τ M ∧ wf τ M.1) (Z.redHit u)) := by
  refine (pr_mono fun c h => (⟨_, h.2⟩ : ∃ u, Z.Hit u c (Z.key c u))).trans
    ((pr_exists _).trans (sum_le_sum fun u _ => ?_))
  have h0 := seed_out u (fun c s => Z.H1 u c (Z.B11 s)) fun c sd s => funext fun _ => by
    unfold H1 Hit tr fm fs; rw [hU_update]
  refine h0.trans_le ((prf_hop Z.B11 (Z.H1 u)).trans (add_le_add_right ?_ _))
  rw [← pr_equiv (⟨fun ω => (ω.2.1, ω.2.2.1, ω.2.2.2, ω.1), fun ω => (ω.2.2.2, ω.1, ω.2.1, ω.2.2.1),
    fun _ => rfl, fun _ => rfl⟩ : t.P × Co t C × t.K × t.K ≃ _)]
  refine pr_mono fun ω h => ?_
  obtain ⟨a, b, d, e⟩ := Z.hitOut_wins u _ _ _ _ h
  refine ⟨_, Z.askAll_mem _ _ _ _, ⟨a, ?_⟩, ⟨b, ?_⟩, d, congrArg cut e⟩
  · have := hw.2 (ω.2.2.1, ω.2.2.2, ω.1) (Z.X.adr ((Z.redHit u).b2 ω.2 ω.1 fun _ => default).1 Z.X.zero)
    rw [Z.X.tw_adr] at this; exact this
  · obtain ⟨x, hx⟩ := pick_some (h.imp fun _ g => And.intro g.1 g)
    have hx' : pick (Z.tr u ω.2.1 (Z.mat1 (ω.2.2.1, ω.2.2.2, ω.1))) _ = some x := hx
    simp only [redHit, hitOut]
    erw [hx']
    exact hw.1 _ _ _ _ (pick_spec hx).1
variable (B9r : t.K → t.Sec → Raw)
theorem shapeE (wd : ℕ → Raw → t.Val) (Y : Skip Z.X) (h3 : Z.X.w = 3) (hf : Flat wd)
    (hB : ∀ k, Z.B9 k = sec (Z.msE wd) (B9r k)) {PRF ITSR UD DSPR : ℝ}
    (h : ∀ u, prf Z.B11 (Z.C1 u) ≤ PRF ∧ prf Z.B12 (Z.C2 u) ≤ PRF ∧
      Z.hops (Z.msE wd) B9r (Z.EEq (Z.playG u)) ≤ 2 * PRF ∧ Z.hops (Z.msE wd) B9r (Z.ENe (Z.playG u)) ≤ 2 * PRF ∧
      itsr Z.G (Z.redItsr u) ≤ ITSR ∧
      (∀ R ∈ [Eq, Ne], ∀ q ∈ [1, 2],
        udW Z.Th (fun x => Z.emb (wd (q + 1) x)) (wd q) (Z.redUdE wd (Z.playG u) Y R q) ≤ UD) ∧
      ∀ j < 3, dsprW Z.Th (fun x => Z.emb (wd (j + 1) x)) (Z.redDsE wd (Z.playG u) Y j) ≤ DSPR) :
    pr Z.Win ≤ cr Z.Htop Z.redCr + 3 * pr Z.HitT + crd t.U * (8 * PRF + ITSR + 6 * UD + 3 * DSPR) := by
  refine (Z.win_main wd Y B9r (by omega) hf hB).trans (add_le_add_right (sum_le_N fun u => ?_) _)
  obtain ⟨a, b, c, d, e, f, g⟩ := h u
  simp only [List.forall_mem_cons] at f
  simp only [termsE, udSum, dsSum, h3, show Ico 1 3 = {1, 2} from rfl, sum_pair (show 1 ≠ 2 by norm_num),
    sum_range_succ, sum_range_zero]
  linarith [f.1.1, f.1.2.1, f.2.1.1, f.2.1.2.1, g 0 (by omega), g 1 (by omega), g 2 (by omega)]
end HashSigs.MarkingChances.Setup
