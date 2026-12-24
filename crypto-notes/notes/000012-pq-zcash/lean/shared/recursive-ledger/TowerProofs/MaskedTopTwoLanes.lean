import TowerProofs.MaskedTopLemmas
import TowerProofs.ResortTopLink
/-! The top with fingerprint, two lanes, mask and lift, on the data and extractor of TopL. -/
set_option synthInstance.maxSize 4000
set_option maxRecDepth 20000
namespace TowerProofs.ReferenceVerifier
open Fmt IndexMaps WeightExact
open TowerProofs.SlotProgramsModel.Rgs (dK0)
namespace TopL
variable (t : TopL) (TB : T2 Q)
def refS : List Ins := t.f.refMS (t.f.padsT t.po) (t.P.cls.getD 12 0) t.lb t.la true
noncomputable def VS : IOP M (BlakeCipher.NF.Cell0 1024) M (M × O) := (IOP.send 74 fun ky => (VMS (coin0 1024) dK0 (unK dK0 ky) t.f t.P TB (t.f.padsT t.po) t.lb t.la (t.q 0) (t.q 1) (t.f.lv.drop 2) t.p t.v t.s).bind fun o => .ret (ky, o)).bind
  fun o => .ret (o.2.1, o.1, o.2.2)
def OkS : Prop := t.Ok ∧ (∀ TB, GoodT t.f t.P TB (t.f.padsT t.po) (t.lb + 4) (t.q 0) (t.q 1) (t.f.lv.drop 2) t.p t.v t.s) ∧ lg (t.f.gg + max t.f.sp (19 + t.f.gg + t.lb)) ≤ 64 ∧ 0 < t.lb
def okS (row : ℕ → ℕ → ℕ) : Bool := let f := t.f; let D := f.padsT t.po
  t.okB row && (List.range (f.gg + (t.lb + 4))).all (fun j => MaskedSides.leaf f t.P.z12 D.lw D.lp row (kpT f (t.lb + 4) j) (kpT f (t.lb + 4) j + 1)) &&
  decide (t.lb + 4 + 1 ≤ f.sp ∧ lg (f.gg + nrT f (t.lb + 4)) ≤ 64 ∧ lg (f.gg + max f.sp (19 + f.gg + t.lb)) ≤ 64 ∧ 0 < t.lb)
variable {t TB}
attribute [local irreducible] okB padsT in
theorem okS_of {row} (hc : t.f.cls = (t.P.z12.cls.getD · 0)) (ht : t.f.ct = ctOf t.P.z12) (cb : t.f.CB = cbQ) (h : t.okS row = true) : t.OkS := by
  simp only [okS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, MaskedSides.leaf] at h
  have o := ok_of hc ht cb h.1.1
  exact ⟨o, fun TB => have g := o.2.1 TB; have n := g.num; ⟨g.lv, g.two, g.ok, ⟨h.2.1, n.2.1, n.2.2.1, n.2.2.2.1, h.2.2.1, n.2.2.2.2.2⟩, g.x, g.lf.1, fun i m => have x := h.1.2 i m; ⟨x.1, x.2.1, x.2.2.1, _, x.2.2.2⟩⟩, h.2.2.2⟩
variable (h : t.OkS)
include h
/-- every client meets the rows on true calls; a listed pair sits in a slot with its lane word -/
theorem safeS : (t.VS TB).Safe (1 / 2 ^ (128 + t.f.X)) (fun T o => let w := fun k => SlotProgramsModel.wd (t.cl T o k) 0
    (∀ k < 2 ^ t.f.gg, (∀ c d, t.P.ct[SlotProgramsModel.ctq t.P.inb c]? = some d → (Rows.gate ((t.cl T o k).cal c) d).2 = Rows.E (Rows.gate ((t.cl T o k).cal c) d).1) ∧ t.P.Sat (w k)) ∧
    KL.Srt t.P t.f.gg t.lb t.la (fun a => prS dK0 o.1 (2 ^ (t.f.gg + t.lb) + a)) w (prS dK0 o.1)) [] := have n := h.1.2.2.1.num.2.2.2.2.2.2
  (IOP.safe_bind _ _ _).mpr fun ky => (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono le_rfl (fun T o _ y => by
    have := y.2; simp only [show ∀ k, pubV t.f (words dK0 t.f o.1) k = t.pub k o.1 from fun _ => rfl, wd_pub h.1] at this
    exact ⟨fun k l => ⟨fun c d e => Rows.n4_sound _ _ ((this.1 k l).1 c d e), (this.1 k l).2⟩, this.2⟩) (safeMS dK0 _ (h.2.1 TB) ⟨n.1, n.2.1, h.2.2⟩ (by show 4096 ≤ 1 + 4 * 1024; omega)))
theorem runS {tv} (a : Tabs t.f t.P TB tv) (ρ x) : ∃ o, (cx0 1024 tv ρ x).Run (t.VS TB) t.refS (x, o) :=
  have ⟨_, _, r⟩ := Cx.runMS1 (C := cx0 1024 tv ρ x) (h.2.1 TB) h.1.2.2.1 ⟨a.n, a.p, a.ml⟩ h.1.1; ⟨_, Cx.Run.map _ _ r⟩
#print axioms okS_of
#print axioms safeS
#print axioms runS
end TopL
end TowerProofs.ReferenceVerifier
