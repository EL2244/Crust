import SharedAccounts.FloorJoin
import SignedFloor.FloorRows
/-! The rows of flr, on a path of dH steps, give FlrJ, so floor_join holds on them. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D : List (Call W)} {z : WB W}
theorem flrJ_of (h : ∀ k < z.c, ∃ r : FRow W Bool, r.p.length + 0 = P.dH ∧ (F.at' z.t).ok (flr (val o) (z.x o (F.at' z.t) k) (z.vw k) r) = true ∧
    (DomainTagNumber.fl, [r.t, r.X (val o)]) :: (climbC o DomainTagNumber.nd r.x r.p ++ climbC o DomainTagNumber.nd r.x (leftOf o r.p)) ⊆ D) : FlrJ F D DomainTagNumber.fl z := fun j hj cl => by
  obtain ⟨⟨t, x, on, p⟩, l, k, s⟩ := h j hj
  simp only [Par.ok, flr, (F.ok z.t).on, cl, all_cons, all_nil, Chk.ok, vand, Bool.false_or, Bool.not_true, Bool.true_and, Bool.and_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at k
  refine ⟨t, _, s (.head _), k.1, ?_⟩
  cases on
  · exact .inl rfl
  · exact .inr ⟨x, p, l, by simp only [floorOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact ⟨⟨Nat.le_of_eq l, rfl⟩, by simpa using k.2⟩, fun _ m => s (.tail _ m)⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.flrJ_of
