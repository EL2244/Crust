import WalletProgram.NodeLaw
import WalletProgram.BlockPartLaw
/-! The setup of the link of the program on the net meets Tie and LaneOk, on the dials that run with real proofs (ts = 1, two = 0; rows sc, spread or recursive). -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe List
variable (cf : Conf) (X : Xt)
/-- h: depth, ports and rows of the history evidence, by row -/
structure Built (pk : W) (h : Bool → Nat × Nat × Nat) : Prop extends Fit cf X where
  o : cf.d.o = opsQuadK 1 pk pk p12C
  one : cf.d.H.hs = hQuad cf.d.P false true (h false).1 (h false).2.1 (h false).2.2 ∧ cf.d.P.dH - cf.d.P.lgE ≤ 24
  two : ∀ u ∈ cf.d.up, 0 < u.1 ∧ u.2.1 = (cf.d.P, cf.d.H) ∧ upP cf.d.P u.2.2.1 = u.2.2.1 ∧ u.2.2.2.hs = hQuad u.2.2.1 false true (h true).1 (h true).2.1 (h true).2.2 ∧ u.2.2.2.hs.start = cf.d.H.hs.start
  vt : ∀ c, (cf.d.sel c).P.vt = .empty
  row : ∀ n, let b := br (setup cf X) n; b.r < 2 ^ 32 ∧ b.d = X.b0.d ∧ AuOk (setup cf X) b (cf.d.sp != 0)
def dials (h : Bool → Nat × Nat × Nat) (n : Nat) : Safe.Dial := let c := cf.d.hi n; ⟨(cf.d.sel c).P, (h c).1, (h c).2.1, (h c).2.2, 0, none⟩
variable {cf X} {pk h} (b : Built cf X pk h)
include b
theorem Built.quadSetup : QuadSetup (setup cf X) (fun _ => cf.d.sp != 0) 1 pk pk p12C (dials cf h) := by
  have p0 : X.b0.par = cf.d.P := b.b0.trans (by cases e : cf.d.up with | none => simp only [Dial.sel, e]; rfl | some u => simp only [Dial.sel, e, Option.map_some, Option.getD_some, (b.two u e).2.1]; rfl)
  have pv n : upP cf.d.P (dials cf h n).par = (cf.d.sel (cf.d.hi n)).P := by have := b.vt (cf.d.hi n); unfold dials Safe.Dial.par upP; dsimp only at this ⊢; rw [Option.map_none, Option.getD_none, ← this]
  have z : cf.d.hi 0 = false := by unfold Dial.hi; cases e : cf.d.up with | none => rfl | some u => have := (b.two u e).1; simp; omega
  refine ⟨b.o, ?_, ⟨p0 ▸ ⟨p0 ▸ b.b0 ▸ b.ok false, b.one.2⟩, fun n => ⟨by rw [p0, pv]; exact b.ok _, Nat.two_pow_pos _⟩⟩, fun n => ⟨by rw [p0, pv]; exact b.par n, ?_, b.row n⟩⟩
  · rw [p0]; simp only [dials, z]; exact b.one.1
  · have r : (OnceLinks.row (setup cf X) n != 0) = cf.d.hi n := by
      unfold OnceLinks.row Dial.hi; dsimp only; cases cf.d.up; rfl; simp only [Option.toList_some, map_cons, map_nil, countP_cons, countP_nil, Option.any_some]; rename_i u; cases decide (u.1 ≤ n) <;> rfl
    have g : let G := ((cf.d.up.map fun u => if cf.d.hi n then u.2.2 else u.2.1).getD (cf.d.P, cf.d.H)).2.hs; G = (dials cf h n).h (cf.d.sel (cf.d.hi n)).P ∧ G.start = cf.d.H.hs.start := by
      unfold dials Dial.sel; dsimp only
      cases e : cf.d.up with
      | none => rw [show cf.d.hi n = false by rw [Dial.hi, e]; rfl]; exact ⟨b.one.1, rfl⟩
      | some u => obtain ⟨-, t1, t2, t3, t4⟩ := b.two u e; cases cf.d.hi n; simp only [Option.map_some, Option.getD_some, Bool.false_eq_true, ite_false, t1]; exact ⟨b.one.1, trivial⟩; exact ⟨t3.trans (congrArg (hQuad · false true _ _ _) t2.symm), t4⟩
    rw [b.par, ← g.1]; exact hs_re (.inr (by show (cf.d.sel _).hs = _; rw [r]; rfl)) g.2
theorem Built.lane : LaneOk (setup cf X) :=
  ⟨⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩, rfl, fun _ _ _ _ => rfl⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.Built.quadSetup
#print axioms WalletNet.PlanLaws.Built.lane
