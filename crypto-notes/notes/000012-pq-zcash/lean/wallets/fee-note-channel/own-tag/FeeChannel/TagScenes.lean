import FeeChannel.TagBytes
import FeeChannel.CheckMutants
import FeeChannel.DayDials
/-! Scenes on a node (mix hash, toy KEM). -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
abbrev Zs := List (Nat × Nat × ChainCircuits.Ev Nat)
def fo := fb.tagged O
def heldO (s : Sc) (sd := 1) := (fo.found O kF.P (HS kF) (au sd) (vr sd) (rows s.ch) []).filter s.live
def bigO (s : Sc) := (heldO s).filter (·.2.v > 20)
def sendO (s : Sc) (r : FeePay.Ask Nat) : Option Sc := do s.run r (← fo.buildO O kF.P box .ofNat (fun _ => true) (au 1) (vr 1) s.x r) 1
def leadO (s : Sc) (v : Nat) (a := fB) (x := 9) := fo.lead O kF.P (HS kF) (au 1) (vr 1) (rows s.ch) [] s.live (s.x + 1) a (v + 2 ^ 56 * x, [])
def payO (s : Sc) (v cap : Nat) (a := fB) := let y := leadO s v a; sendO s (mk (y.2 ++ bigO s) y.1 cap (70 + v + s.x))
def bare (ins : List (PK Nat × Note Nat)) (pub : Nat := 0) : FeePay.Ask Nat := ⟨ins, [], pub, 2, .ofNat ((vals ins).sum - pub - 2), {}, 0, 95⟩
/-- a hostile plan: draft and memo edits, tagd read with slot n off -/
def evO (s : Sc) (r : FeePay.Ask Nat) (n : Nat := 0) (ed : Draft Nat → Draft Nat := id) (em : Memo Nat → Memo Nat := id) (sd := 1) : Option (Plan Nat) := do
  let p ← fo.plan O kF.P box .ofNat (fun _ => true) (au sd) (vr sd) s.x r ed
  let c ← (p.q.outsAt kF.P).find? (fo.isChg O kF.P (au sd) (vr sd) ·.1); let l := fo.gs O (au sd) (vr sd) (((p.q.outsAt kF.P).filter (· != c)).map (·, r.2.head?))
  pure (p.withMemo (fo.putF O (em (fo.wantO O (Po n) (au sd) (vr sd) p.q (← p.q.chg O kF.P).v c l))))
def ixO (tip : Nat) (l : List (Rwf Nat)) := fo.indexH O kF.P 1 dgM 1 tip l []
def seO (n sd : Nat) (v : SrvH Nat) (a : WalH Nat) := let f (w : Bool) := fo.syncT O (Po n) (HS kF) (au sd) (vr sd) 1 dgM w v a; (f false).getD ((f true).getD a)
def lite (s : Sc) (sd := 1) (f := 0) (a : WalH Nat := {}) (n := 0) := let v := { ixO s.ch.length (rows s.ch) with nf := fun _ _ => none }      -- no nf table
  let w := seO n sd v (fo.backH O (Po n) (HS kF) (au sd) (vr sd) 1 f a); (w, (fo.balT O kF.P (HS kF) (au sd) (vr sd) v w).map fun l => (l.map (·.v.toNat)).mergeSort)
def byFiles (s : Sc) := ((fo.day O kF.P (HS kF) (au 1) (vr 1) 1 dgM (Ft.bat O (vr 1)) 0 (kF.P.x s.ch.length) 20 0 (ixO s.ch.length (rows s.ch)) {}).map fun a => (vals ((a.S.filter fun x => !a.dead.any (·.2 == x)).eraseDups.filterMap fun | .hld _ y => some y | _ => none)).mergeSort).getD []
def tell (w : String) (s : Option Sc) (f := 0) (a : WalH Nat := {}) := s.elim s!"{w}: NO RUN" fun s => let b := (vals (heldO s)).mergeSort
  s!"{w}: mined {bareOk kF s.toScn}, words {(rows s.ch).map (·.2.memo.length)}, blocks {b}, lists {(lite s 1 f a).2} {(lite s).2 == some b}, files {byFiles s}, B {(lite s 2).2}"
def o0 := (sendO {} depositAsk).getD {}
def o1 := (payO o0 30 5).getD {}
def taleO := (do payO (← payO o1 20 4) 10 3).getD {}
def idl (s : Sc) (n : Nat) : Sc := { s with toScn := s.idle n }
def byO (s : Sc) (r : FeePay.Ask Nat) (ed : Draft Nat → Draft Nat := id) (em : Memo Nat → Memo Nat := id) := do let p ← evO s r 0 ed em 3; pure (← s.run r p 1 3, p)
def gifted (thin : Bool) : Option Sc := do
  let (s, p) ← byO o0 (mDeposit [py fM 40 0] 40) (outTo ({ · with pk := gift.pk O kF.P })); let n ← (p.q.acts false).find? (·.v == 40)
  let s ← sendO s (mk [(gift, n)] (py fB 3 9) 5 81)
  if !thin then pure s else
  let b ← (rows s.ch).getLast?; let g ← (fo.outgoing O kF.P (fo.ovk O (vr 1)) b.2).head?; let e ← fo.evid O kF.P (HS kF) (au 1) (vr 1) [(gift, n)] b.2 g
  sendO s (mk ((heldO s).filter fun y => y.2.v == 4 || y.2.v == 32).reverse (py fB 6 9 (.inr e)) 3 82)
def zOf (s : Sc) (a := fB) := evs [(leadO s 1 a).1]
/-- two memos: kind 0 fat, 1 thin, 2 close, 3 no payee; planned on the good branch, mined on the other -/
def swapO (s : Sc) (k : Nat) (i := 0) : String := Option.getD (do
  let r := mDeposit [py (full O kF.P fo (au 1, vr 1, 9)) 50 0] 50
  let (g, _) ← byO s r; let (b, _) ← byO s r id fun m => { m with fat := m.fat.map fun e => { e with tau := e.tau ^^^ 1 } }
  let c := (heldO g).filter (·.2.v == 50); let y := leadO g 30
  let q := if k = 0 then mk c (py fB 30 0) 9 95 else if k = 1 then mk (y.2 ++ c) y.1 4 95 else bare (if k = 2 then y.2 ++ c else c)
  let p ← fo.buildO O kF.P box .ofNat (fun _ => true) (au 1) (vr 1) g.x q
  pure (tell s!"two memos, kind {k}, {i} blocks on" ((idl · i) <$> b.run q p 1) s.ch.length (lite g).1)) "NO RUN"
def aged (z : Bool) : Option Sc := do
  let s := idl (← payO (← payO o0 5 10) 5 10 fM) 3; let y := leadO s 1
  let i := y.2 ++ (leadO s 1 fM).2; (idl · 4) <$> sendO s (if z then mk i y.1 2 95 else bare i)
end LedgerRules.Safe.Demo
