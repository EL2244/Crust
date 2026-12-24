import FeeChannel.TagBytes
import FeeChannel.OwnTag
/-! A press under chkO on 32 B words is a log entry of bytes_tag, with k = 1. -/
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS
theorem tag_bytes {o : Ops W4} (e : o.num = numW) {P Hs K n d} {Fm : Fam o P Hs} {y : Pr W4} {ys ln dp ls ss au vr} {zf : SReq W4 → List (W4 × W4 × Ev W4)} (z : zf y.q = evs ys)
    (v : y.c.avk o d y.sd = au → y.c.view o y.sd = vr) : let X := (pfB o K n).tagged o
    press o (Fm.at' y.t) d y.sd (X.chkO o (Fm.at' y.t) ys) y.c y.en ln y.q = some (dp, ls, ss) → Pf.Tag X 1 au vr zf Fm d (y, .inl ys, ss) := by
  intro X h
  have L : Wd o X.toPS := wd_bytes (q := n) e
  obtain ⟨_, _, c, _⟩ := press_inv h
  refine ⟨⟨_, _, _, _, h, runs_tag L rfl (Fm.ok _).on ys⟩, fun a => ?_⟩
  have b := v a
  subst a b
  exact ⟨rfl, z ▸ tagd_tag L rfl (Fm.ok _).on c, ys, rfl, lead_tag L rfl (Fm.ok _).on c⟩
theorem Pf.Tag.h {W} [DecidableEq W] {o : Ops W} {P Hs k d au vr zf x} {X : FeePay W} {Fm : Fam o P Hs} (t : Pf.Tag X k au vr zf Fm d x) : Pf.TagH X k au vr zf Fm d x :=
  t.imp_right fun t ea _ e => let ⟨a, b, _, u, v⟩ := t ea; ⟨a, b, Sum.inl.inj (u.symm.trans e) ▸ v⟩
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.Pf.Tag.h
#print axioms LedgerRules.ChainCircuits.FeePay.tag_bytes
