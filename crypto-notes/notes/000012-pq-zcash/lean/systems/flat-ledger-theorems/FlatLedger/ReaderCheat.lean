import FlatLedger.RealWidthPaying
import FlatLedger.EventsFire
/-! At the real sizes, At holds on a run that is accepted with Dev with probability 1/16: the reader's error, spent in full.
Also an adder without its fill. -/
open Classical TapeTheorems
set_option maxRecDepth 4000
namespace FlatLedger.SpendWidths
open Par Gate Gate.OneCallLayout Honest
noncomputable def tr16 : Tree kit2.build.sys.Query kit2.build.sys.Ans := .coin 16 (Law.uniform _) fun _ => .leaf
noncomputable def cheatOn (U : View P) (cl : U.Clean) (rg : U.Rng (fm Z)) : kit2.build.Line tr16 where
  fresh _ := List.nodup_nil
  Acc H := H.1 = 0
  Reader _ := False
  Clash _ := False
  view _ := U
  claims _ := []
  claims_named _ := List.nil_subset _
  Rev _ _ := False
  job _ := run.J
  proofs _ := []
  δ := 0
  ops _ := opsOf U.ch U.len
  pruned _ _ := ⟨(trail_valid cl.valid _).1.symm, (trail_valid cl.valid _).2.symm⟩
  tr _ _ := cl.tr
  approved _ := cl.approved
  ranged _ _ := rg
  read _ _ h := h.1.elim
noncomputable def cheat := cheatOn V3 late_dev.1 late_dev.2.1
theorem acc16 : cheat.play.game.line.law.P cheat.Acc = 1 / 16 := by
  refine (Tree.E_coin kit2.build.sys.oracle _).trans ?_
  refine (Finset.sum_congr rfl fun i _ => congrArg _ (Law.E_const _ (ind (i = 0)))).trans ?_
  simp [Law.uniform, ind]
theorem reader_cheat : cheat.At 0 (2 ^ 112) ∧
    cheat.play.game.line.law.P (fun H => cheat.play.Acc H ∧ cheat.play.Three H) = 1 / 16 ∧
    ∀ H, Dev (cheat.view H).A (cheat.view H).lg (cheat.view H).ch (cheat.view H).named := by
  have out : ∀ H π, π ∉ cheat.play.game.line.Out H := fun H π h => by
    change π ∈ ite _ (List.toFinset []) ∅ at h
    split_ifs at h <;> simp at h
  have jw : run.J.wide V3 = [] := by simp [Job.wide, dwide, run]
  have js : run.J.short V3 = [] := by simp [Job.short, dshort, dwide, run]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by change Fintype.card Bool ≤ _; simp, fun _ => le_rfl, ?_,
    (Law.P_false _).le.trans (by positivity),
    fun ty i _ => (TapeTheorems.Toy.never _ fun H tp ⟨π, hπ, _⟩ => out H π hπ).trans (by positivity),
    (TapeTheorems.Toy.never _ fun H tp h => ?_).trans (by positivity),
    ((Law.P_mono _ fun H h => cheat.play.not_found P.bits ?_ h).trans (Law.P_false _).le).trans (by positivity)⟩, ?_,
    fun _ => late_dev.2.2.2.2.2⟩
  · refine ((Law.P_mono _ fun _ h => h.1).trans acc16.le).trans ?_
    have : (0 : ℝ) ≤ 2 * (2 ^ 112 + 1) ^ 2 / 2 ^ 256 := by positivity
    have e : (2 : ℝ) ^ 112 / 2 ^ 116 = 1 / 16 := by norm_num
    linarith
  · unfold MainLine.ExtBrk at h
    rw [dif_neg (by rintro ⟨_, -, π, hπ, -⟩; exact out H π hπ)] at h
    refine cheat.play.brk_none (fun _ => ?_) h
    change NC P (V3.all [] ++ run.J.wide V3)
    rw [jw, List.append_nil]
    have s : V3.all [] ⊆ V3.all [w true, w false] := by
      simp only [View.all, List.zip_nil_right, List.flatMap_nil, List.append_nil]; exact List.subset_append_left _ _
    exact fun x hx y hy => late_dev.2.2.2.1 x (s hx) y (s hy)
  · change NoColl _ (V3.short ++ run.J.short V3)
    rw [js, List.append_nil]; exact not_not.mp late_dev.2.2.2.2.1
  · exact (congrArg _ (funext fun H => propext (and_iff_left (.inr (.inr late_dev.2.2.2.2.2))))).trans acc16
end FlatLedger.SpendWidths
namespace FlatLedger.Gate
/-- Without the fill of the free word, fee + * = cap can be met with fee 2 and cap 1. -/
theorem add_wraps : Adder 64 (bits 2) (bits (2 ^ 64 - 1)) (bits 1) := by
  rw [add_mod_iff, val_bits_lt (by norm_num), val_bits_lt (by norm_num), val_bits_lt (by norm_num)]; norm_num
end FlatLedger.Gate
