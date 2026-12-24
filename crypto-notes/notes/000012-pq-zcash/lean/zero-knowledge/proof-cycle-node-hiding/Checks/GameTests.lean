import NodeHiding.FamilyUnlinkability
import NodeHiding.LedgerPrivacyInstance
/-! The games show what the page says they show. -/
open Classical
noncomputable section
namespace DefinitionChecks
open Reproofs Law MaskedHiding NodeHiding NodeHiding.HidingResults PrunedLedger

/-- one request q, then f of the answer -/
def once {Req Ans : Type} (q : Req) (f : Ans → Bool) : Adversary Req Ans := ⟨fun _ => ret (some q), fun l => ret (l.any fun a => f a.2)⟩

/-- a release that shows the input of its last step gives advantage 1, with no failure -/
theorem release_shown :
    let g := fun b : Bool => releases (once () fun a : Option Bool => a == some true) (fun _ => (Op.last (Ob := Unit) b).run)
      (fun _ => ret none) (fun _ i => ret i) (fun _ => some) (fun _ r => ret r.2) 8 1 1
    adv ((g false).map Prod.fst) ((g true).map Prod.fst) = 1 ∧ ∀ b, ((g b).Pr fun o => o.2.2 = true) = 0 := by
  simp [adv, w_eq, releases, playS, retry, Op.run, Pr, once]

variable {K F Id Rt Pf Dt Z As W Ω Msg C J Td Tau : Type} [Field K] [Finite K] [Field F] [Finite F] [Fintype J] [Finite Ω] [Nonempty Ω]
  {a : ℕ} (Fn : Td → Tau) (N : Tau → Node K F Id Rt Pf (Dt × Option Td) Z As W Ω Msg C J a 8) (ids : Set Id)
/-- the real game answers with a step on the input asked, and Sim with a step on the base -/
theorem sim_games (td base q f) :
    realG N ids 8 1 8 (Fn td) (once q f) = ((N (Fn td)).two.step 8 q.1.1 q.1.2).map f ∧
    simG Fn N ids 8 1 8 td base (once q f) = ((N (Fn td)).two.step 8 q.1.1 (simIn td (base q.1.1.1))).map f := by
  constructor <;> exact ext_E fun g => by simp [realG, simG, stepG, playS, once, Two.step]

/-- In the ledger's game, a pair that counts and releases a version shows the records and the result of a step on that
side's input.  Such pairs occur in splice_runs. -/
theorem ledger_shows {U Q : ℕ} {Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob : Type} (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob)
    (P S s τ ξ E R h B m o Y an) (n : Fin Q) (hc : w.chk τ m o)
    (ha : Agree P R (cmOf E.H ([false, true].flatMap fun t => (R.names t m).filterMap (R.plain t))) m)
    (hr : (moveR P S E h B (m.move s)).1 = .form Y an) (f a) :
    (w.byte P S never s (some true) τ ξ E (.move m o fun _ a => .out (a.any f)) R h B n).eval id a
      = f (a (n, w.stm Y an, w.inner τ ξ E h n m o)) := by
  simp only [World.byte, hc, ha, never, hr, n.2]
  simp [Adv.eval]
end DefinitionChecks
