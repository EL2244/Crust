import WalletProgram.PlanLaw
import WalletProgram.SetupTies
/-! LawP on the dials that are built. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames
variable {cf X pk h} (b : Built cf X pk h)
theorem Built.fitP : FitP cf X b.quadSetup.fam (fun _ => cf.d.sp != 0) := ⟨b.toFit, b.quadSetup.tie, b.lane.1, by rw [b.o]; show numW 0 = _; decide +kernel,
  by unfold Dial.hi; cases e : cf.d.up with | none => rfl | some u => have := (b.two u e).1; simp; omega⟩
theorem lawP_built {st} (dq : ∀ r ∈ cf.tb.rows, r.d = cf.dq) (cap : cf.tb.cap ≤ 256) (k : ∀ a b, TransparentLane.pkOf FixedLane.prim a b < 2 ^ 256) :
    OnceLinks.Gives (fun _ => planC cf X st b.quadSetup.fam (fun _ => cf.d.sp != 0)) fun G U => ConsentProgram.LawP (linkK cf X st) (readK cf X st) U G :=
  lawP b.fitP dq k fun i l => by rw [b.o]; show (numW i).toNat = i; rw [numW, W4.toNat_ofNat (by omega)]; omega
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawP_built
