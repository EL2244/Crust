import LinkProofs.AuthJoinRows
import LinkProofs.FundGadgets
/-! Rows OutputRoot, ActSum, FeeJoin, FeeStart. -/
namespace PrimeDesign.CircuitLink
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop} {base : Base}
attribute [local irreducible] swap Dv.val ev md
theorem Der.fee {a n A p f m u} (h : Der E C base (.loose (.act a n A) p)) (c : FundsRows.FeeP E C f m u) (e : (n.toNat + MAX) % 2 ^ 72 = (u + m) % 2 ^ 72) :
    Der E C base (.loose (.bun a 0 0) (p ++ [.word f])) :=
  let ⟨_, _, _, _, _, _, au, fee, ep, em, cap, _, k⟩ := c
  h.one (wt := .feeJoin _ au fee _ ep em cap ⟨0, [], [], [], 0⟩) (ok_bind.mpr ⟨_, k n e, ok_pure.mpr rfl⟩)
theorem Der.seed {a f} (c : FundsRows.FeeP E C f 0 MAX) : Der E C base (.loose (.bun a 0 0) [.word f]) := by
  obtain ⟨_, _, _, pk, psi, rcm, au, fee, ep, em, cap, ⟨z, z'⟩, k⟩ := c
  obtain rfl := Nat.le_zero.mp z'
  obtain rfl := Nat.le_zero.mp z
  have k := k 0 (by decide)
  rw [Int.sub_self] at k
  exact .step (.soft (.feeStart pk psi rcm au a ep em)) none none (fun _ e => by cases e) (fun _ e => by cases e) (ok_bind.mpr ⟨_, k, ok_pure.mpr rfl⟩)
theorem outputRoot_ok : (r1 13 outputRoot).Sound := fun X y _ _ base l _ h w _ hl _ =>
  have o := w.toOk
  (lone_ok w).bind fun _ f => (FundsRows.output_ok w).bind fun _ ⟨_, k⟩ => (eqd_ok o).bind fun _ e1 => (eqd_ok o).bind fun _ e2 => (eq1_ok o).bind fun _ e3 =>
    (extra_ok o).bind fun _ ex => (alu_ok o (.inr (ev_k o 1))).bind fun a ha => actOut_ok o (by
      have h2 := ha.2
      rw [ev_add, ev_k o, ev_k o, not_nat, ev_nil] at h2
      rw [ev_scl, ev_add, ev_k o, ← net_neg ha.1 (ev y l.i).isLt h2]
      rw [nt, w_eq e1, w_eq e2, e3] at k
      exact f ex (k base _ (kid13 hl)) rfl)
theorem actSum_ok : Rule.Sound ⟨14, 14, actSum⟩ := fun X y _ _ base l r h w _ hl hr =>
  have o := w.toOk
  (both_ok w).bind fun _ ⟨lL, lR, f⟩ => (eqd_ok o).bind fun _ e => (alu_ok o bit0).bind fun a ha => (alu_ok o ha.1).bind fun b hb => (band_ok o).bind fun c hc =>
    actOut_ok o (by
      have h2 := ha.2
      have dr := kid14 hr
      rw [ev_nil] at h2; rw [← w_eq e] at dr
      rw [hc, ev_k o, and255, ← net_add h2 hb.2]
      exact f (((kid14 hl).loose lL).acts (dr.loose lR)) rfl)
theorem feeJoin_ok : (r1 14 feeJoin).Sound := fun X y _ _ base l _ h w _ hl _ =>
  have o := w.toOk
  (left_ok w).bind fun _ ⟨lL, f⟩ => (FundsRows.feeG_ok w).bind fun g c => (extra_ok o).bind fun _ ex => (plus_ok o).bind fun t ht => (FundsRows.net_ok o).bind fun _ hn =>
    bunOut_ok o (by
      have := c.2.1; have := c.2.2.1
      rw [w_d0]
      exact f ex (((kid14 hl).loose lL).fee c (hn.trans (congrArg (· % 2 ^ 72) (add_nat ht (by unfold MAX nt at *; omega))))) rfl)
theorem feeStart_ok : (r0 feeStart).Sound := fun X y _ _ base _ _ h w _ _ _ =>
  have o := w.toOk
  (lone_ok w).bind fun _ f => (FundsRows.feeG_ok w).bind fun g c => (extra_ok o).bind fun _ ex => (eq1_ok o).bind fun _ e1 => (eq1_ok o).bind fun _ e2 =>
    bunOut_ok o (by
      rw [nt, nt, e1, e2, ev_nil, ev_k o, show (0 : K).toNat = 0 from rfl, show MX.toNat = MAX from rfl] at c
      rw [w_d0]; exact f ex (.seed c) rfl)
end PrimeDesign.CircuitLink
#print axioms PrimeDesign.CircuitLink.outputRoot_ok
#print axioms PrimeDesign.CircuitLink.actSum_ok
#print axioms PrimeDesign.CircuitLink.feeJoin_ok
#print axioms PrimeDesign.CircuitLink.feeStart_ok
