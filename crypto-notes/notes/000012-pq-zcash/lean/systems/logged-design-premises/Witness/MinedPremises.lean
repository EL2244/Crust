import PayingToy.PaidClosedCase
import MergedToy.MergedClosedCase
import Join.WeightsToBounds
import Premises.Outs
/-! The mined payments meet Mean and Stage1, and a run of the first stage outputs an octet with a group present. -/
open Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine LoggedLedger.Frame WitnessLedger WitnessLedger.Par WitnessLedger.Real Prog
/-- The real run ends on a chain about as often as the game on blocks does. -/
theorem Bare.ends {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (Y : Bare is P) (ch) :
    Y.p.val Y.X.μ (fun tr o => ind (GroupKit.Ends Y ch tr o)) (fun _ => none) ≤
      Y.game.M.law.P (fun H => ((Y.game.chain H).1.len, (Y.game.chain H).2) = ch) + Y.Q * ((Y.Fd + Y.Q : ℕ) / Fintype.card S.Link) := by
  refine (Calls.lifted Y.vet (kk := fun tm o => ind (((trail Y.δ (Y.ops tm o)).1.len, (trail Y.δ (Y.ops tm o)).2) = ch)) (fun _ _ => ind_le_one _)
    (fun _ _ => ind_nonneg _) (fun tr tm o ag => ind_mono fun b => ?_) _ Y.p _ _ [] _ _ Calls.start Y.costs (by simp)).trans
    (add_le_add (val_tree _ _ _ _ _).ge le_rfl)
  have : Y.ops tm (Y.vet tr o) = Y.moves tr o := by
    refine List.map_map.trans (List.map_congr_left ?_)
    rintro (_ | b) -
    · rfl
    refine congrArg (Op.apply _ _) (funext fun xs => decide_eq_decide.mpr ⟨fun ⟨mo, _, c⟩ => ?_, fun ⟨mo, v, c⟩ => ?_⟩)
    · exact ⟨(Bool.and_eq_true_iff.mp mo).1, of_decide_eq_true (Bool.and_eq_true_iff.mp mo).2, c⟩
    · exact ⟨Bool.and_eq_true_iff.mpr ⟨mo, decide_eq_true v⟩, fun z hz => (Y.acc _ _ (v z hz)).imp fun _ =>
        And.imp_left fun x e he => ag _ _ (x e he), c⟩
  rw [this]; exact b
end LoggedLedger
namespace GroupKit
open LoggedLedger TapeTheorems TapeTheorems.CompiledLine LoggedLedger.Frame WitnessLedger WitnessLedger.Par WitnessLedger.Real
/-- The game on blocks of a case. -/
noncomputable abbrev Case.game (a : Case) := (a.X.bare.whole.reading a.Θ.seals a.Θ.call).game
theorem Case.stage1 (a : Case) : a.game.Stage1 false := a.X.bare.stage1 a.Θ.seals a.Θ.call (no_node (a.built.sized a.kit) a.K0) fun _ _ _ _ => rfl
/-- **The premises of out_reads**, at T = 2^120: the program that mines a payment plays stage 1, and some run outputs an octet with a group present. -/
theorem stage1_met : ∃ a : Case, a.T = 2 ^ 120 ∧ a.c.level = 1 / 2 ∧ a.Pays 7 ∧ ∃ (s : a.game.Stage1 false) (H π c : _), s.flat.Out H π ∧ c ∈ s.flat.gs π.rc.id π.rc.hd := by
  obtain ⟨a, t, l, p⟩ := paid_120
  refine ⟨a, t, l, p, a.stage1, ?_⟩
  obtain ⟨-, -, -, D, -, -, pr⟩ := p
  let ch := (102, [((⟨101, D.f⟩ : a.V.par.Mined), D.x)], minted (P := a.V.par) 0 D.mint)
  have w := a.work
  have QT : a.X.Q ≤ 2 ^ 120 := t ▸ w.QT
  have b : a.Pr (Ends a.X.bare ch) ≤ _ + (a.X.Q : ℝ) * ((a.X.Fd + a.X.Q : ℕ) / Fintype.card a.C.Link) := le_trans (le_of_eq (by
      refine .trans ?_ ((Wp.val_track a.X.bare.X.μ (fun _ => a.X.toReads.whole) (fun tr o => ind (Ends a.X.bare ch tr
        (a.Θ.seals.v9 (tr ∘ a.Θ.call) (a.Θ.seals.read (tr ∘ a.Θ.call)) o))) a.X.p _).symm.trans
          (Wp.val_track a.X.bare.X.μ _ (fun tr o => ind (Ends a.X.bare ch tr o)) a.X.bare.whole.p _).symm)
      refine congrArg (a.X.p.val _ · _) (funext₂ fun tr o => congrArg (fun m => ind (((trail _ m).1.len, (trail _ m).2) = ch)) ?_)
      refine List.map_map.trans ((List.map_congr_left ?_).trans List.map_map.symm)
      rintro (_ | b) -
      · rfl
      have e : (b.ents.map (a.Θ.seals.read (tr ∘ a.Θ.call))).map Ent.bare = (b.ents.map id).map Ent.bare := by simp [a.Θ.seals.read_bare]
      exact congrArg (Op.apply _ _) (funext fun xs => decide_eq_decide.mpr (and_congr_right' ⟨Reads.Cov.bare e.symm, Reads.Cov.bare e⟩))))
    ((a.X.bare.whole.reading a.Θ.seals a.Θ.call).ends ch)
  have c := a.game.M.clash_prob _ _ w.hQ w.hT w.QT
  have k := a.game.kappa a.Θ.seals (by positivity) le_rfl ((a.X.bare.whole.lazy _ _ a.Θ.beside).mono w.QT)
  have : ∃ H, a.game.M.Open H ∧ ((a.game.chain H).1.len, (a.game.chain H).2) = ch := by
    by_contra n
    have u := (a.game.M.law.P_mono (A := fun H => ((a.game.chain H).1.len, (a.game.chain H).2) = ch) (B := fun H => a.game.M.Clash H ∨ a.game.Misread H)
      fun H e => or_iff_not_imp_left.2 fun x => a.game.misread fun y => n ⟨H, ⟨x, y⟩, e⟩).trans (Law.P_or _ _ _)
    have lk : (2 : ℝ) ^ 256 ≤ Fintype.card a.C.Link := by exact_mod_cast a.built.lk
    have t' : (a.T : ℝ) = 2 ^ 120 := by rw [t]; norm_num
    have q : (a.X.Q : ℝ) ≤ 2 ^ 120 := by exact_mod_cast QT
    have f : ((a.X.Fd + a.X.Q : ℕ) : ℝ) ≤ 9 * 2 ^ 120 := by have := a.fields; exact_mod_cast (by omega : a.X.Fd + a.X.Q ≤ 9 * 2 ^ 120)
    have b1 : (a.X.Q : ℝ) * ((a.X.Fd + a.X.Q : ℕ) / Fintype.card a.C.Link) ≤ 2 ^ 120 * (9 * 2 ^ 120 / 2 ^ 256) := by gcongr
    have b2 : 1.5 * (a.X.Q : ℝ) * a.T / Fintype.card a.C.Link ≤ 1.5 * 2 ^ 120 * 2 ^ 120 / 2 ^ 256 := by rw [t', mul_div_assoc, mul_div_assoc]; gcongr
    have b3 : 2 * (a.T + 1 : ℝ) ^ 2 / Fintype.card a.Θ.seals.V.Lab ≤ 2 * (2 ^ 120 + 1) ^ 2 / 2 ^ 256 := by rw [t']; gcongr; exact lk
    have b4 : (a.T : ℝ) * max 0 (1 / 2 ^ 133) = 1 / 2 ^ 13 := by rw [t]; norm_num
    have := pr.trans (b.trans (add_le_add (u.trans (add_le_add (c.trans b2) (((add_zero _).ge.trans_eq (by rw [zero_mul])).trans
      (k.trans (add_le_add b4.le b3))))) b1))
    norm_num at this
  obtain ⟨H, o, e⟩ := this
  obtain ⟨u, h⟩ := Game.found1 a.stage1 o (z := (⟨101, D.f⟩, D.x)) (by rw [(Prod.mk.inj e).2]; exact .head _) (g := 0) (one_pos.trans_eq (congrArg groups D.two).symm)
  exact ⟨H, u.1, u.2, h.1, h.2.1⟩
end GroupKit
namespace MergedToy
open LoggedLedger TapeTheorems TapeTheorems.CompiledLine LoggedLedger.Frame
/-- **The premises of both_mean**, at n = 2^111 and one value of the constants: the program that mines a payment under a merge proof. -/
theorem mean_met : ∃ a : Case, a.n = 2 ^ 111 ∧ a.r.level = 1 / 2 ∧ a.Pays ∧
    Mean (C := bytes a.C) (R := fun _ => framed (WideNodeRig.Rig.sizes a.S a.k2 a.kind a.emb a.slice) a.D.w) a.r (a.r.W a.r.cm) a.N a.n (Law.uniform Unit)
      (fun _ => (a.X.bare.reading a.Θ.seals a.Θ.call).game) (fun _ (k : Bool) => bif k then a.r.W 64 else a.r.W a.r.dg) fun _ => .refl Bool := by
  obtain ⟨a, t, l, p⟩ := paid_111
  have e := WideNodeRig.Rig.tied (D := a.D) a.V a.row
  exact ⟨a, t, l, p, Mean.of (C := bytes a.C) (srows_sealed _ a.row) (fun _ => a.both.built_of (bytesB a.T.sy a.T.P.p a.D a.R0 a.hR) a.parsed)
    (fun _ => (congrArg₂ ((a.X.bare.reading a.Θ.seals a.Θ.call).game.ledgerGame.use.Hyp a.X.Q a.n a.N) e.1 e.2).mp a.work) fun _ => a.names⟩
end MergedToy
#print axioms GroupKit.stage1_met
#print axioms MergedToy.mean_met
