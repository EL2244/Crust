import FeeChannel.InstanceScenes
import FeeChannel.ListMode
/-! Mutants: one check off, an attack that the node (all checks on) mines. A = 1 pays, B = 2 is paid, M = 3 is A's hostile host's own account.
    Slot 113 is the range test of SHOW, which builds no bundle. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
def O := kF.o
def Po (n : Nat) : Par := { kF.P with off := (· == .slot n) }
def fB := full O kF.P fb aB
def fM := full O kF.P fb (au 3, vr 3, 5)
def py (a : AdF Nat) (v x : Nat) (h : AdF Nat ⊕ ChainCircuits.Ev Nat := .inl a) : PyF Nat := ⟨a.pk, dg O a, (v + 2 ^ 56 * x, []), h⟩
/-- a hostile plan of account sd: edits of draft and memo; every output but the change is entered for the first payee -/
def evil (s : Sc) (r : FeePay.Ask Nat) (ed : Draft Nat → Draft Nat := id) (em : Hd Nat → Memo Nat → Memo Nat := fun _ => id) (sd := 1) : Option (Plan Nat) := do
  let p ← fb.plan O kF.P box .ofNat (fun _ => true) (au sd) (vr sd) s.x r ed
  let c := ((p.q.outsAt kF.P).find? (fb.isChg O kF.P (au sd) (vr sd) ·.1)).getD (⟨0, 0, 0, 0⟩, 9)
  pure (p.withMemo (fb.putF O (em p.q.hd (fb.want O kF.P (au sd) (vr sd) p.q (← p.q.chg O kF.P).v c
    (fb.gs O (au sd) (vr sd) (((p.q.outsAt kF.P).filter (· != c)).map (·, r.to.head?)))))))
def dev (n : Nat) (r : FeePay.Ask Nat) (p : Plan Nat) := (press O (Po n) 1 1 (fb.chk O (Po n) r.to) (cd 1) ((cd 1).tag O 1 1) none p.q).isSome
def strict (r : FeePay.Ask Nat) (p : Plan Nat) := (fb.chkS O kF.P r.to (au 1) (vr 1) p.q).isSome
def outTo (f : Note Nat → Note Nat) (d : Draft Nat) : Draft Nat :=
  { d with acts := d.acts.mapIdx fun i => Option.map fun a => if i + 1 = d.acts.length then ({ a.1 with nt := f a.1.nt }, a.2) else a }
def feeTo (n : Note Nat) (d : Draft Nat) : Draft Nat := { d with chg := n.pk, rc := some n.rcm }
def mk (ins : List (PK Nat × Note Nat)) (y : PyF Nat) (cap z : Nat) : FeePay.Ask Nat :=
  ⟨ins, [y], 0, .ofNat cap, .ofNat ((ins.map (·.2.v.toNat)).sum - y.bx.1 % 2 ^ 56 - cap), {}, 0, z⟩
def big (s : Sc) := s.held.filter (·.2.v > 20)
def s0 : Sc := (Sc.send {} depositAsk 3).getD {}
def g0 : GoF Nat := fb.go O (au 1) (vr 1) (py fB 1 9) 4242      -- a payment to B that never was
def b0 (A v : Nat) := (fb.batK O (au 1) (vr 1) g0, bat O g0.l (fb.cm O g0) 9 A (.ofNat v))
def ev0 (p : Plan Nat) : ChainCircuits.Ev Nat := let c := p.q.cells.getLast?.getD ⟨[], [], 0, 0, 0, 0, false, none⟩
  ⟨fb.cm O g0, 9, alOf O kF.P c.z 0 (.ofNat p.q.cells.length), c.blinds.headD 0, c.blinds.map (owOf (val O) p.au), rest O kF.P p.au p.q⟩
def mDeposit (ys : List (PyF Nat)) (v : Nat) : FeePay.Ask Nat := ⟨[], ys, -(40 + v : Nat), 10, 30, { coin := 3 }, 0, 91⟩
def dgL (l : List (Nat × Nat)) : Nat := mix 400 (l.flatMap fun y => [y.1, y.2])
def srv (X : FeePay Nat) (G : Nat) (s : Sc) := X.index O kF.P G dgL s.ch.length (rows s.ch) []
def ses (X : FeePay Nat) (n sd G : Nat) (v : Srv Nat) (a : Wal Nat) := (X.sync O (Po n) (HS kF) (au sd) (vr sd) G dgL (fun _ => v.tip / kF.P.E + 1) 0 v a).getD a
def bal (a : Wal Nat) := (unspent a).map (·.v.toNat)
/-- the light Sync from nothing on the true server -/
def light (s : Sc) (sd := 1) := bal (ses fb 0 sd 2 (srv fb 2 s) {})
/-- B syncs on a liar, then (after back) on the true server -/
def lied (G : Nat) (lie : Srv Nat → Srv Nat) (X : Sc → FeePay Nat := fun _ => fb) (h := 99) (n : Nat) (s : Sc) :=
  bal (ses (X s) n 2 G (srv (X s) G s) ((X s).back O (Po n) (HS kF) (au 2) (vr 2) G h (ses (X s) n 2 G (lie (srv (X s) G s)) {})))
def vals (l : List (PK Nat × Note Nat)) := l.map (·.2.v.toNat)
def say (n : Nat) (what : String) (x : Option (Sc × FeePay.Ask Nat × Plan Nat)) (loss : Sc → Bool) (next : Sc → Plan Nat → Option Sc := fun s _ => some s) : String :=
  match x.bind fun (s, r, p) => ((s.run r p 1).bind (next · p)).map (r, p, ·) with
  | none => s!"{n} NO RUN {what}"
  | some (r, p, t) => s!"{n} off passes {dev n r p}, on passes {dev 0 r p}, chkS {strict r p}, mined {bareOk kF t.toScn}, loss {loss t}: {what}"
def noB (v : Nat) (s : Sc) := !(vals (s.held 2)).contains v
def one (s : Sc) (r : FeePay.Ask Nat) (ed : Draft Nat → Draft Nat := id) (em : Hd Nat → Memo Nat → Memo Nat := fun _ => id) := (evil s r ed em).map (s, r, ·)
def s1 (x : Nat) : Sc := (s0.send (s0.ask 30 x [] 5 78) 2).getD {}
def late : Option (Sc × FeePay.Ask Nat × Plan Nat) := let s : Sc := { s1 1 with toScn := (s1 1).idle 2 }
  let y := fb.lead O kF.P (HS kF) (au 1) (vr 1) (rows s.ch) [] s.live 0 fB (20, []); one s (mk (y.2 ++ big s) y.1 4 79)
def gift : PK Nat := ⟨au 1, 555, 556, ChainCircuits.key O (vr 1) 3 0⟩
def gotV (n : Nat) (s : Sc) := (fb.got O (Po n) (HS kF) (au 2) (vr 2) (rows s.ch)).map (·.2.v.toNat)
def byM (r : FeePay.Ask Nat) (ed : Draft Nat → Draft Nat := id) (em : Hd Nat → Memo Nat → Memo Nat := fun _ => id) := do
  let p ← evil s0 r ed em 3; pure (← s0.run r p 1 3, p)
def rd (n : Nat) (what : String) (s : Option Sc) (f : Nat → Sc → List Nat := gotV) : String :=
  s.elim s!"{n} NO RUN" fun s => s!"{n} reader off {f n s}, on {f 0 s}, mined {bareOk kF s.toScn}: {what}"
/-- two first contacts whose nonces were ground to agree on 8 B (2^32 work; here un is bent on those words) -/
def bent (s : Sc) : FeePay Nat := { fb with un := fun w => if (rows s.ch).any (N O ·.2.toHd 1 == w) then 0 else w }
def twin : Option Sc := [30, 20].foldlM (fun s v => do
  let (_, r, p) ← one s (mk (big s) (py fB v 0) 5 v) id fun _ m => { m with fat := m.fat.map ({ · with tau := fb.tag O fB.tagKey 0 }) }; s.run r p 1) s0
def maul (y : (Nat × Body Nat) × (Fat Nat × Nat) × Nat) : (Nat × Body Nat) × (Fat Nat × Nat) × Nat := (y.1, ({ y.2.1.1 with u := 0 }, y.2.1.2), y.2.2)
/-- list mode -/
def dgM (l : Lst) : Nat := mix 401 (dgL l.1 :: l.2)
/-- place-0 words ground to agree on 8 B -/
def bent0 (s : Sc) : FeePay Nat := { fb with un := fun w => if (rows s.ch).any (fun b => (filed kF.P b).head? == some w) then 0 else w }
def mutants : List String := [
  s!"light = block on the instance: A {light taleF} {vals taleF.held}, B {light taleF 2} {vals (taleF.held 2)}",
  say 0 "control, fat" (one s0 (mk (big s0) (py fB 30 5) 5 78)) (noB 30),
  say 0 "control, thin" (one (s1 5) ((s1 5).ask 20 6 [] 4 79)) (noB 20),
  say 103 "the output pays M" (one s0 (mk (big s0) (py fB 30 0) 5 78) (outTo ({ · with pk := fM.pk }))) (noB 30),
  say 104 "B's compact address, M's keys" (one s0 (mk (big s0) (py fB 30 0 (.inl fM)) 5 78)) (noB 30),
  say 105 "j + 2^128 (106 still refuses)" (let a := full O kF.P fb (au 2, vr 2, 2 ^ 128 + 1); one s0 (mk (big s0) (py a 30 0) 5 78)) (noB 30),
  say 106 "tag mauled" (one s0 (mk (big s0) (py fB 30 0) 5 78) id fun _ m => { m with fat := m.fat.map fun e => { e with tau := e.tau ^^^ 1 } }) (noB 30),
  say 107 "thin slot mauled" (one (s1 5) ((s1 5).ask 20 6 [] 4 79) id fun _ m => { m with bx := (m.bx.1 ^^^ 1, m.bx.2) }) (noB 20),
  say 107 "thin place mauled" (one (s1 5) ((s1 5).ask 20 6 [] 4 79) id fun _ m => { m with p := m.p ^^^ 1 }) (noB 20),
  say 108 "thin past x" late (noB 20),
  say 109 "baton planted as M's fee note" (do
    let (s, p) ← byM (mDeposit [] 0) (feeTo (b0 0 0).2); one s (mk (b0 (p.q.hd.A O) 9 :: big s) (py fB 20 0 (.inr (ev0 p))) 4 79)) (noB 20),
  say 110 "thin on an inner fee note" (do
    let r := mk (big s0) (py fM 30 0) 5 78; let p ← evil s0 r; let s ← s0.run r p 1
    one s (mk (s.held.filter (·.2.v == 4) ++ big s) (py fB 20 0 (.inr (ev0 p))) 4 79)) (noB 20),
  say 111 "baton planted as an output" (do
    let (s, p) ← byM (mDeposit [py fM 9 0] 9) (outTo fun n => (b0 n.psi 9).2); let n ← (p.q.acts false).find? (·.v == 9)
    one s (mk (b0 n.psi 9 :: big s) (py fB 20 0 (.inr { ev0 p with os := [owOf (val O) (au 1) (ev0 p).bl] })) 4 79)) (noB 20),
  say 112 "the fee note goes to M" (one s0 (mk (big s0) (py fB 30 0) 5 78) (feeTo ⟨fM.pk, 0, 1, 0⟩)) (fun s => !(vals s.held).contains 4),
  say 112 "baton of no payment; the next, thin, press passes all checks" (one s0 (mk (big s0) (py fM 30 0) 5 78) (feeTo (b0 0 0).2)) (noB 20) fun s p => do
    let r := mk (b0 (p.q.hd.A O) 4 :: big s) (py fB 20 0 (.inr (ev0 p))) 4 79; let y ← evil s r; guard (dev 0 r y && strict r y); s.run r y 1,
  say 114 "link opened from a gift, then w = 55 at cap 5; block copies find 54, light copies do not" (do
    let (s, p) ← byM (mDeposit [py fM 9 0] 9) (outTo ({ · with pk := gift.pk O kF.P })); let n ← (p.q.acts false).find? (·.v == 9)
    let s ← s.send (mk [(gift, n)] (py fB 3 5) 5 81) 1; let q := (← s.lg.head?).1; let b ← (rows s.ch).getLast?
    let g ← (fb.outgoing O kF.P (fb.ovk O (vr 1)) b.2).head?; let e ← fb.evid O kF.P (HS kF) (au 1) (vr 1) [(gift, n)] b.2 g
    one s (mk (s.held.filter (fun y => y.2.psi == q.hd.A O) ++ big s) (py fB 20 6 (.inr e)) 55 79) ({ · with cap := 5 }))
    (fun s => (vals s.held).contains 54 && !(light s).contains 54),
  say 115 "no own entry; block copies find 90, light copies do not" (one {} depositAsk id fun _ m => { m with fat := [] })
    (fun s => (vals s.held).contains 90 && !(light s).contains 90),
  say 119 "no change output, n = 2" (do
    let s ← s0.send (s0.ask 30 5 [] 15 78) 2; let r := s.ask 10 6 [] 3 79
    one s (mk (r.ins.take 1) (← r.to.head?) 3 79) fun d => { d with hd.n := 2, acts := d.acts.set 1 none }) (noB 10),
  say 122 "the baton is not at place 0" (let r := (s1 5).ask 20 6 [] 4 79; one (s1 5) { r with ins := r.ins.reverse }) (noB 20),
  rd 116 "entry for B, output to M: a receipt that is no leaf" ((byM (mDeposit [py fB 9 0] 9) (outTo ({ · with pk := fM.pk }))).map (·.1)),
  rd 117 "no tag: copies on the list and on blocks disagree" ((byM (mDeposit [py fB 9 0] 9) id fun _ m => { m with fat := m.fat.map ({ · with tau := 0 }) }).map (·.1)),
  rd 118 "tag and j under the other class key: credit links two addresses" ((byM (mDeposit [py fB 9 0] 9) id fun h m =>
    let k := fb.tagKey O (fb.ik O (vr 2)) (1 - fb.cls O (fb.ik O (vr 2)) 77); let s := N O h 1
    { m with fat := m.fat.modifyHead ({ · with tau := fb.tag O k (fb.cut 8 s), j := fb.hide O 16 2 k s 77 }) }).map (·.1)),
  rd 120 "thin past x: copies that stop asking at x disagree" (late.bind fun (s, r, p) => s.run r p 1),
  rd 121 "A reads change in a foreign bundle" ((byM (mDeposit [] 0)).map (·.1)) fun n s => vals (fb.found O (Po n) (HS kF) (au 1) (vr 1) (rows s.ch) []),
  rd 123 "a true row of another list place is served" (some taleF) (lied 2 fun v => { v with ent := fun w _ => v.ent w 0 }),
  rd 124 "equal list rows, one entry served twice" twin (lied 4 (fun v => { v with ent := fun w _ => v.ent w 1 }) bent),
  rd 125 "equal list rows, the entry of another window" twin (lied 1 (fun v => { v with ent := fun _ => v.ent 1 }) bent),
  rd 126 "a true row that does not file the word ends watch and note" (some taleF) (lied 2 fun v => { v with nf := fun _ _ => some ((rows taleF.ch).getLast?) }),
  rd 127 "an empty list" (some taleF) (lied 2 fun v => { v with lst := fun _ => some [] }),
  rd 128 "a fake block with the true list and a mauled entry, then the fork" (some taleF) (lied 2 (fun v => { v with ent := fun w i => (v.ent w i).map maul }) (h := 1))]
#eval mutants.forM IO.println
end LedgerRules.Safe.Demo
