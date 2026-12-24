import ShieldedLedger.UpgradeChains
import ShieldedLedger.ComposedChain
/-! Upgrades and the pruned validator together; P t differs only in on, cap, fin, sizes. -/
namespace ShieldedLedgerModel
inductive BQReach (Pn : Nat → Params) (En : Nat → Env) : Led × QS → Prop
  | init : BQReach Pn En ({}, QS.init)
  | step {s q q'} (x : QEvt) : BQReach Pn En (s, q) → CoreOK rulesQT (En s.ctx.length) s x.e →
      qstep (Pn s.ctx.length) (En s.ctx.length) s q x = some q' → BQReach Pn En (apply {} (En s.ctx.length) s x.e, q')
theorem cinv_congr {P P' : Params} {s} (e : P.dig = P'.dig ∧ P.c = P'.c ∧ P.g = P'.g ∧ P.G = P'.G ∧ P.K = P'.K)
    (I : CInv P s) : CInv P' s := by
  cases P; cases P'
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  exact ⟨⟨⟨I.inv.1.1, fun x => ⟨(I.inv.1.2 x).ex, (I.inv.1.2 x).lt, (I.inv.1.2 x).one⟩⟩,
    fun x => ⟨(I.inv.2 x).win, (I.inv.2 x).bF, (I.inv.2 x).FL, (I.inv.2 x).root, (I.inv.2 x).kept⟩⟩, I.t⟩
/-- so binv, b_solvency, b_once, b_cover hold under QT across upgrades -/
theorem bq_refine {Pn : Nat → Params} {En s} (hP : ∀ t, (Pn t).ok)
    (fix : ∀ t u, (Pn t).dig = (Pn u).dig ∧ (Pn t).c = (Pn u).c ∧ (Pn t).g = (Pn u).g ∧ (Pn t).G = (Pn u).G ∧ (Pn t).K = (Pn u).K)
    (h : BQReach Pn En s) : BReach En s.1 ∧ CInv (Pn 0) s := by
  induction h with
  | init => exact ⟨.refl _, cinv_init _⟩
  | step x _ hc hq ih =>
    have := qstep_sound (hP _) (cinv_congr (fix 0 _) ih.2) hc hq
    exact ⟨.step _ ih.1 this.1, cinv_congr (fix _ 0) this.2⟩
end ShieldedLedgerModel
