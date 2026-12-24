import RowVerifier.RowKnowledge
/-! The native verifier of a row (riding form): one message a coin, no appendix. -/
open Finset Classical
namespace TowerProofs.SlotPrograms.Row
open IP
variable {K Qq Msg Cell S : Type} [Field K] (R : Row K Qq Msg Cell S)
noncomputable def VN : IOP Msg Cell S R.C.O := .coin 0 fun c => seq (33 + R.F.LR) fun l => (run (.send 0 fun g => (R.F.front.bind R.C.tl).bind fun z => .ret (g, z)) l).elim .rej
  fun a => R.C.rd (R.C.seed c, cmb R.C.B (R.C.k + R.C.r) (R.C.dK a.1.1)) a.1.2
variable {R}
/-- acceptance: ground coins, Fr.six, both equations of each column -/
theorem run_VN {O c t w u} {l : List (Msg × Cell)} (e : R.C.dK = R.F.dK) (n : l.length = 33 + R.F.LR) (a : l[0]?.bind (R.F.cta ·.2) = some t) (b : l[32 + R.F.LR]?.bind (R.C.qch ·.2) = some w)
    (h : ∀ j x, 0 < j → j < 32 + R.F.LR → l[j]? = some x → R.F.ch (R.gb j) x.2 = some (R.co x.2)) (o : ∀ j, O (R.C.ps w j) (u j)) : let q := l.map fun x => (R.F.dK x.1, R.co x.2); let z := (R.C.seed c, cmb R.C.B (R.C.k + R.C.r) (q.getD 0 (0, 0)).1)
    R.C.ck z (R.F.out (R.F.coOf (R.F.ta t) q) (R.F.SOf (R.F.ta t) q) (q.getD (31 + R.F.LR) (0, 0)).1) (q.getD (32 + R.F.LR) (0, 0)).1 w u → SqueezeOracle.Run O R.VN (.inr c :: l.flatMap fun x => [.inl x.1, .inr x.2]) z := by
  obtain ⟨g, y, eg, ey, r⟩ := runEnds n a b h
  dsimp only; rw [eg, ey, ← e]; intro k
  refine .coin ?_; rw [← n, ← List.append_nil (List.flatMap _ _)]; refine Run_seq _ _ ?_
  rw [r, ← e]; exact Run_readF _ _ _ u o (by rw [if_pos k]; exact .ret)
variable [Fintype K] [Fintype Qq] [Fintype Cell] [CharP K 2] {ε : ℝ}
attribute [local irreducible] seq Fr.front in
theorem soundN (h : R.OK ε) (u) : IOP.Safe ε (fun T z => R.F.P.Holds (R.F.wit (R.C.ex T z)) R.F.u) R.VN [u] :=
  coin_mono (fun c s => seq_safe h.F.e0 (V_safe s) _ _ fun l _ s => by cases e : run _ l; exacts [trivial, s _ e]) (Fr.sound h.F h.C h.e u)
#print axioms soundN
end TowerProofs.SlotPrograms.Row
