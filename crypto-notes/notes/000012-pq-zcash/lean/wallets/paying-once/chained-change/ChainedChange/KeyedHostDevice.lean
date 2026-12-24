import ChainedChange.DatedKeys
import ChainedChange.KernelInstanceKit
/-! Host and device for keyed lines on the example kit: seed 1 is the account, seed 2 the payees and the thief, who also holds the viewing key. The host keeps an item as n and sends the pair it n = [key, rest]; n = key + 16 number + 256 date (+ 4096 for a line); key 3 = the own change address, 4 = the root; r0 = 2. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.LineRules List
def kO : Kit Nat := { kitL with
  P := { kitL.P with vt := virtD false }, ok := { kitL.ok with }, hl := nofun, slot := fun N => .d (ι := false) N fun _ => rfl }
theorem kO_isD : IsD false (NS kO) := isD_d _ fun _ => rfl
abbrev oo := kO.o
def pkk (sd j : Nat) := (key kO sd j).pk oo kO.P
def au1 := (key kO 1 0).au
def cfLine (l : List Nat) : Bool := l == [6]
def orow (b : U) (nk := 10) : Nat × Row Nat U Bool := (8, ⟨[9, nk, 11], [b], [], []⟩)
def ex (e : String) (x : Option α) : Except String α := x.elim (.error e) .ok
def putS (s : Scn Nat) (p : Plan Nat) (sd := 1) (fee := 0) : Except String (Scn Nat) := do
  let a := arch oo kO.P (HS kO) s.ch; let n := s.ch.length
  let r ← ex "prove" (a.ancs[n]?.bind fun an => proveWith oo kO.P (HS kO) an (a.find oo kO.P n) ((HS kO).build oo a.views) (fun _ => true) (nks kO sd) p [] fee)
  pure { s with X := ← ex "steps" (steps kO s.X r.2), ch := [r.1] :: s.ch }
/-- three notes of the account, one of the thief, deposited under a one-time key -/
def world : Except String (Scn Nat × (Nat → Nat × Note Nat)) := ex "world" do
  let (p, s) ← Scn.plan kO {} 1 (pay kO [] [(pkk 1 1, 60), (pkk 1 2, 50), (pkk 1 3, 40), (pkk 2 4, 30)] (-180) 0 (pkk 1 0) 2)
  let (b, s) ← s.prove kO (HS kO) (nks kO 1) p 0
  pure (s.mine [b], fun i => (i + 1, p.dr.outs.getD i ⟨0, 0, 0, 0⟩))
def it (n : Nat) : It Nat := [n % 16, n / 16]
def rl (l : List Nat) := rollI oo 0 (l.map it)
def KS' (st : Bool) : Kr Nat := ⟨(·.headD 0), (·.getD 1 0 % 16), (·.getD 1 0 / 16 % 16), ([·, 0]), (256 ≤ ·.getD 1 0), st, 4, 2, fun m y => y.headD 0 < 16 && m.pk == if y.headD 0 = 3 then pkk 1 5 else pkk 2 (y.headD 0), fun h l => h.vbal == 0 || !l.isEmpty⟩
abbrev KR := KS' false
def kx0 (x : Nat) : Nat := DummySlotRows.key (val oo) false (orow 0 (20 + x)).2 (owOf (val oo) au1 8)
inductive Tq | lf (l : List Nat) | nd (a b : Tq)
def lg (l : List Nat) : Lg Nat := (rl l.tail, it (l.headD 0))
def Tq.w : Tq → Nat | lf l => rl l | nd a b => oo.H tj [a.w, b.w]
def Tq.all : Tq → List Tq × List (Nat × Nat) | lf l => ([lf l], []) | nd a b => (a.all.1 ++ b.all.1, (a.w, b.w) :: (a.all.2 ++ b.all.2))
def Tq.put (x : Nat) (f : List Nat → List Nat) : Tq → Option (List Nat × List (Bool × Nat) × Tq)
  | lf l => if l.headD 0 % 16 = x then some (l, [], lf (f l)) else none
  | nd a b => ((a.put x f).map fun r => (r.1, (false, b.w) :: r.2.1, nd r.2.2 b)) <|> (b.put x f).map fun r => (r.1, (true, a.w) :: r.2.1, nd a r.2.2)
def putF (x : Nat) (f : List Nat → List Nat) : List Tq → List Nat × List (Bool × Nat) × List Tq
  | [] => ([x], [], []) | t :: r => match t.put x f with | some y => (y.1, y.2.1, y.2.2 :: r) | none => let y := putF x f r; (y.1, y.2.1, t :: y.2.2)
structure Hk where (n : Note Nat) (ev : LineRules.Ev Nat) (j : Nat) (f : List Tq)
structure Sk extends Scn Nat where (KL OL : List (Kp Nat) := [])
structure Ak where
  leads : List Hk := []
  (orgs pay look : List Nat := [])   -- look x + 16: the line on x has the bit all
  ins : List (Nat × Note Nat) := []
  (date nk memo out : Nat := 0) (b : U := 0) (sd cap : Nat := 1) (rule spend file : Bool := true) (flat half offl root nr up : Bool := false)
  (burn : List Nat := []) (xk : Nat := 15) (win cpk fpk : Option Nat := none)   -- O rows not named; key of a public payment item (16: none); items shown; owner of the second change, the fee note
  deal : Option (List (List Nat)) := none      -- roots of each change
  plant : Option (Nat × List Tq) := none
  lab : Option (List Tq) := none
  grow : Option (List Nat → List Nat) := none  -- what a move does to its log, if not the rule
  ed : Kx Nat → Kx Nat := id
  (seed : Option (List Nat) := none) (fin : Plan Nat → Plan Nat := id) (dr : Draft Nat → Draft Nat := id)   -- a payee's seed words; the memo; tau and the fee note
def labW (f : List Tq) := oo.H tset (0 :: f.map Tq.w)
def buildK (off : Nat → Bool) (s : Sk) (a : Ak) : Option (Plan Nat × Kx Nat × List Hk) := do
  let ins := (if a.spend then a.leads.map (5, ·.n) else []).eraseDups ++ a.ins
  let t0 := a.leads.flatMap (·.f) ++ a.orgs.map (.lf [·]); let t1 := if a.flat then t0.flatMap (·.all.1) else t0
  let ext := if a.out = 0 || a.xk == 16 then [] else [a.xk + 256 * a.date + 4096]
  let top (k j : Bool) (l : List Nat) := l.headD 0 % 256 + 16 * k.toNat + 256 * a.date + 4096 * j.toNat
  let mv (lk : Bool) (add : List Nat) (r : List (Mo Nat) × List Tq) (x : Nat) := let u := !lk || a.up || x == 0 && off 199 && !(ext.isEmpty && a.pay.isEmpty); let f := a.grow.getD fun l => top u (!lk) l :: (add ++ l)
    let y := putF x f r.2; let k := a.win.getD ((y.1.findIdx fun w => w % 16 == x && w / 16 % 16 + 2 ≤ y.1.headD 0 / 16 % 16) + 1)
    (r.1 ++ [(lg y.1, lg (f y.1), ⟨lk, !lk && a.look.contains (x + 16), u, ((f y.1).tail.take ((f y.1).length - 1 - y.1.length)).map it, y.2.1, rl (y.1.drop k), (y.1.take k).map it⟩)], if off 178 then r.2 else y.2.2)
  let l0 := (a.pay.foldl (mv false []) ([], t1)).1.map fun m => m.2.1.2.headD 0 + 16 * m.2.1.2.getD 1 0
  let r := a.pay.foldl (fun r x => mv false (if a.look.contains (x + 16) then l0.filter (· % 16 != x) ++ ext else []) r x) ([], t1)
  let r := (a.look.filter (· < 16)).foldl (mv true (l0 ++ ext)) r
  let (t2, op) := match r.2 with | .nd x y :: l => if a.half then (x :: y :: l, [(x.w, y.w)]) else (r.2, []) | _ => (r.2, [])
  let deal := a.deal.getD [range t2.length]
  let fs := deal.map fun g => (g.head?.map fun i => g.tail.foldl (fun (y : J × Tq) i => (.nd y.1 (.at i), .nd y.2 (t2.getD i (.lf [])))) (.at i, t2.getD i (.lf []))).toList
  let pays := a.pay.filter (· != 3)
  let os : List (Nat × Nat × (Nat × List Nat) × Option (List Tq)) := fs.zipIdx.map (fun (f, i) => ((a.cpk.filter fun _ => i = 1).getD (pkk 1 5), if i = 0 then (ins.map (·.2.v.toNat)).sum - 5 * pays.length - a.cap - a.out - 17 * (fs.length - 1) else 17,
    (tk, [if a.offl then 5 else 6]), some (a.lab.getD (f.map (·.2))))) ++ a.plant.toList.map (fun y => (pkk 1 5, 0, (y.1, [6]), some y.2)) ++ pays.zipIdx.map fun y => (pkk 2 y.1, 5, (244, a.seed.getD [y.2]), none)
  let q : Req (Note Nat) Nat := { ins := ins.map fun y => ((0, y.1), y.2), outs := os.map fun y => (y.1, y.2.1, oo.H y.2.2.1.1 y.2.2.1.2), pub := a.out, cap := a.cap, chg := a.fpk.getD (pkk a.sd 0), memo := [a.memo], ext := { coin := 0 } }
  let d ← draft oo kO.P (fun _ => true) (fun y => key kO a.sd y.2) (kO.P.x s.ch.length) q 77
    ((if a.root || a.leads.isEmpty && a.rule && a.sd == 1 && !a.nr then [orow a.b 24] else []) ++ if a.file then (a.orgs ++ a.burn).eraseDups.map fun x => orow a.b (20 + x + a.nk) else [])
  let d := a.dr d
  let d : Draft Nat := { d with acts := d.acts.zipIdx.map fun ((y : Option (Act Nat × Nat × HX Nat)), (i : Nat)) => y.map fun (y : Act Nat × Nat × HX Nat) =>
    match (os[i - ins.length]?).filter fun _ => ins.length ≤ i with
    | some (_, _, sd, some l) => let w := oo.H tk [i - ins.length, if off 161 then 0 else labW l]; let psi := oo.H DomainTagNumber.pad [d.rho, w]; ({ y.1 with nt := { y.1.nt with psi, rcm := rcmOf oo sd psi } }, y.2.1, w, y.2.2.2)
    | _ => y }
  let p ← d.close oo kO.P box (fun x => .ofNat x) (range d.acts.length)
  let g ← ins.head?; let ev : LineRules.Ev Nat := ⟨d.tr, g.2.rcm, (key kO a.sd g.1).bl, oo.H DomainTagNumber.nk [nks kO a.sd g.1], g.2.psi, g.2.v.toNat⟩
  let hs := (d.outs.zip os).zipIdx.filterMap fun (y : (Note Nat × Nat × Nat × (Nat × List Nat) × Option (List Tq)) × Nat) => y.1.2.2.2.2.map (⟨y.1.1, ev, y.2, ·⟩ : _ → Hk)
  pure (a.fin p, a.ed ⟨a.leads.map fun h => ⟨h.n, h.ev, [6], [h.j], 0, h.f.map Tq.w⟩, a.orgs.map (·, a.b), r.1, a.date, ext.map it, if a.flat then t0.flatMap (·.all.2) else [], op,
    (hs.zip fs).map fun y => ⟨y.1.n, [y.1.j], d.rho, 0, y.2.map (·.1), ev, [6]⟩, (os.drop (if a.offl then 0 else fs.length)).map (·.2.2.1)⟩, hs)
def vr1 := ChainCircuits.key oo 1 4 0
-- dial 193 also tests klive; dial 199 gives the strict mode
/-- key x stands for H(fp, b); key 6 is dated 1 -/
def hK (x : Nat) : Nat × U := (oo.H 243 [oo.num (1 + 2 ^ 64 * 1 + 2 ^ 128 * 1 + 2 ^ 192 * 1 : Nat), pkk 2 x, oo.H 242 [7]], if x = 6 then 1 else 0)
def dtK := dtd oo (fun x => oo.H 136 (starC oo (hK x)).2) ([1, 2, 3, 6].map hK) 0
def allK (off : Nat → Bool) (q : SReq Nat) (x : Kx Nat) := krule oo off false cfLine (KS' (off 199)) true au1 kx0 q x ++ (201, dtK x) :: if off 193 then klive oo off false cfLine KR kO.P au1 vr1 kx0 (· == 5) [0, 1, 2, 5] q x else []
def devK (off : Nat → Bool) (x : Kx Nat) (_ : Nat) (q : SReq Nat) : Bool := pass off (allK off q x)
def Sk.press (s : Sk) (off : Nat → Bool) (a : Ak) : Except String (Plan Nat × List Hk × Sk) := do
  let (p, x, hs) ← ex "build" (buildK off s a); let r := a.sd == 1 && a.rule
  match sign oo kO.P box (if r then devK off x else fun _ _ => true) a.sd p.q with
  | some d => pure (p, hs, { s with log := d.2 ++ s.log, KL := if r then (p.q, x) :: s.KL else s.KL, OL := if a.offl then (p.q, x) :: s.OL else s.OL })
  | none => .error s!"device {((allK off p.q x).find? fun c => !(off c.1 || c.2)).map (·.1)}"
def Sk.put (s : Sk) (p : Plan Nat) (sd := 1) (fee := 0) : Except String Sk := do pure { s with toScn := ← putS s.toScn p sd fee }
/-- two plans, proved on one anchor, in one block -/
def Sk.both (s : Sk) (p q : Plan Nat) : Except String Sk := do
  let a ← s.put p; let b ← Sk.put { a with ch := s.ch } q; pure { b with ch := (a.ch.headD [] ++ b.ch.headD []) :: s.ch }
instance : Inhabited Hk := ⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, 0, []⟩⟩
def Sk.go (s : Sk) (off : Nat → Bool) (a : Ak) : Except String ((Nat → Hk) × Sk) := do let (p, h, s) ← s.press off a; pure ((h.getD · default), ← s.put p a.sd)
def Sk.wait (s : Sk) (n : Nat) : Sk := { s with toScn := s.idle n }
/-- the conclusions of shownX, onceW, chanX, trueL, paid, findX against the true logs; strict (short runs): a press that pays shows each earlier one -/
def Sk.fine (s : Sk) (st := false) : Bool := let ps := (bodies s.ch).filterMap fun b => s.KL.find? (·.1.hd == b.toHd)
  ps.all (fun p => ((p.1.acts false ++ (p.1.chg oo kO.P).toList).filter fun n => n.v == 5 || n.pk == pkk 2 1).length ≤ p.2.lines.length && (p.2.lines.map KR.kx).Nodup && p.2.ms.all (fun m => m.2.2.past.all fun y => !KR.isL y || ps.any fun u => (u.2.lines ++ u.2.ext).contains y) &&
    ((ps.any fun u => u.2.chgs.any fun g => (p.1.acts true).contains g.n) || (req oo false au1 p.1).any (·.1 == kx0 4))) &&
  (!st || (ps.filter fun p => !p.2.lines.isEmpty || p.1.hd.vbal != 0).Pairwise fun p q => (p.2.lines ++ p.2.ext).any fun y => q.2.ms.any (·.2.2.past.contains y)) &&
  (range 7).all fun x => ((ps.flatMap fun p => (p.2.ms.filter (KR.kx ·.2.1.2 == x)).map (p, ·)).foldl (fun (a : List (It Nat) × Nat × Bool × List (Nat × Nat)) y => let m := y.2; let i := a.2.1 + (!m.2.2.look || x == 0 && st && !(y.1.2.ext.isEmpty && y.1.2.lines.isEmpty)).toNat
    (m.2.1.2 :: ((if m.2.2.look || m.2.2.all then y.1.2.lines.filter (· != m.2.1.2) ++ y.1.2.ext else []) ++ a.1), i,
      a.2.2.1 && m.2.2.past.isPrefixOf a.1 && a.2.2.2.all (fun e => e.1 + 2 ≤ a.2.1 || a.1.length ≤ e.2 + m.2.2.past.length) && KR.nm m.1.2 == a.2.1 && KR.dt (a.1.headD []) ≤ KR.dt m.2.1.2,
      (i, a.1.length) :: a.2.2.2)) ([it x], 0, true, [])).2.2.1
/-- a press off the line; the root row and O_0 with a split; two openings in one block; a merge with a batch (bit all); a press ahead through a carry; a rival; a look with O_6; a public payment; a reset; a line whose window is cut -/
def storyK (fork : Bool) : Except String Sk := do
  let (s, n) ← world
  let (_, s) ← Sk.go ⟨s, [], []⟩ no { ins := [n 2], pay := [1], offl := true, rule := false, memo := 99 }
  let (h, s) ← s.go no { ins := [n 0], orgs := [0], look := [0], deal := some [[0], []] }
  let (p, a, s) ← s.press no { leads := [h 0], orgs := [1], pay := [1], date := 1 }
  let (q, b, s) ← s.press no { leads := [h 1], orgs := [2], pay := [2], date := 1 }
  let s ← s.both p q
  let (p, a', s) ← s.press no { leads := a ++ b, date := 1, pay := [1, 2], look := [17] }
  let (q, c, s) ← s.press no { leads := a', pay := [1], look := [2], date := 2, half := true, deal := some [[0], [1]] }
  let (r, _, s) ← s.press no { leads := a, pay := [1], date := 2, memo := 7, flat := true }
  if fork then s.put r else
  let s ← (← s.put p 1 1).put q
  let (h, s) ← (s.wait 5).go no { leads := c.take 1, orgs := [6], look := [6, 0], out := 2, date := 3, flat := true, b := 1 }
  let (h, s) ← s.go no { leads := h 0 :: c.drop 1, root := true, b := 2, memo := 8 }
  pure (← s.go no { leads := [h 0], pay := [1], date := 3 }).2
/-- strict mode: a line on 1, an opening on 2, a public payment, each with a look at 0 -/
def storyS : Except String Sk := do
  let (s, n) ← world; let (h, s) ← Sk.go ⟨s, [], []⟩ (· == 199) { ins := [n 0], orgs := [0, 1], pay := [1], look := [0] }
  let (h, s) ← s.go (· == 199) { leads := [h 0], orgs := [2], pay := [2], look := [0] }; pure (← s.go (· == 199) { leads := [h 0], out := 2, look := [0] }).2
end LedgerRules.Safe.Demo
