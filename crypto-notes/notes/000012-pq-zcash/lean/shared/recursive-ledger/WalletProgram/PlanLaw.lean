import WalletProgram.PlanFileLaws
import WalletProgram.ScreenFitsAct
import WalletProgram.UnconditionalLinkLaws
/-! LawP, whole, on the recursive design. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames
theorem lawP {cf X st F sp} (t : FitP cf X F sp) (dq : ∀ b ∈ cf.tb.rows, b.d = cf.dq) (pk : ∀ a b, TransparentLane.pkOf FixedLane.prim a b < 2 ^ 256) (num : ∀ i < cf.tb.cap, (cf.d.o.num (i : Nat)).toNat = i) :
    OnceLinks.Gives (fun _ => planC cf X st F sp) fun G U => ConsentProgram.LawP (linkK cf X st) (readK cf X st) U G := ⟨(lawP_gives t).1, fun G ms a w s g => have h := (lawP_gives t).2 G ms a w s g
  { aid := lawP_aid, about := lawP_about, ins := h.ins, fits := fun {_ o} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i b _ => law_fits (a' := o) dq pk num (clean t s g).mono i b, form := h.form, lives := h.lives, void := h.void, meet := h.meet, rid := h.rid }⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawP
