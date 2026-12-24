import WalletProgram.WalletTypes
import LedgerRules.QuorumBuild
/-! Plans: pool payment, deposit, withdrawal, lane payment. Pure. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits
variable (cf : Conf)
/-- anchor, paths and history rows at a length: from the archive, or advice -/
abbrev Hy := Dial → Ora → List Bk → Nat → Option (Anc W × (W → Option (Path W Bool)) × (List (Bool × W × U) → Option (List (Row W U Bool))))
def hyF : Hy := fun e _ ch n => let a := archM e (blks ch); a.ancs[n]?.map (·, a.find e.o e.P n, e.hs.build e.o (a.views.take n))
def hyS : Hy := fun e a _ n => (a.anc n).map (·, a.find n, e.H.asm (e.P.x n) [] a.row)
def Conf.th : Nat := if cf.n = 1 then 1 else cf.t
def Conf.at (l : Nat) : Dial := cf.d.sel (cf.d.hi l)
def Conf.of (p : Plan W) : Dial := cf.d.sel (cf.d.nb p.q.hd.branch)
def dig (x : FixedLane.Sc) : W := (x.head FixedLane.cz).1
def Pl.ins (p : Pl) : List W := (p.plan.toList.flatMap fun y => (y.q.acts true).map (·.cm cf.d.o)) ++ p.sec.toList.flatMap (·.ins.map (coinW ·.id))
def Pl.txid (p : Pl) : W := match p.plan with | some y => y.q.hd.m cf.d.o cf.d.P | none => (p.sec.map dig).getD .z
def Pl.till (p : Pl) : Nat := match p.plan with | some y => y.q.hd.till.toNat | none => (p.sec.map (·.exp - 1)).getD 1
def Pl.hi (p : Pl) : Bool := match p.plan with | some y => cf.d.nb y.q.hd.branch | none => cf.d.hi (p.y - 1)
def Pl.lives (p : Pl) (l : Nat) : Bool := (p.plan.isNone || p.hi cf || !cf.d.hi l) && p.plan.all (l ≤ cf.d.hs.exp ·.dr.x1.toNat) && p.sec.all (l < ·.exp)
def Pl.may (p : Pl) (first : Option Nat) (l a : Nat) : Bool := let P := cf.d.P; (p.hi cf == cf.d.hi l && (p.sec.isNone || p.y ≤ l + 1 && FixedLane.cz.branch p.y == FixedLane.cz.branch (l + 1))) && a ≤ l && p.plan.all fun y =>
  (y.dr.x1 + 1 == 0 || mayProve y.dr.x1.toNat (P.x a) (first.map P.x)) && l ≤ cf.d.hs.exp (P.x a) && (first.isSome || a ≤ HostTiming.grid P (P.ancAt l))
/-! Size and fee. -/
def pad (x : FixedLane.Sc) : FixedLane.Sc := { x with ins := x.ins.map fun i => { i with tris := i.tris.map ({ · with ev := .replicate 17088 0 }) } }
def secF (x : Option FixedLane.Sc) (cells body : Nat) : WalletRules.Form := ⟨cells, body, (x.map fun x => (TransparentLane.secC.enc (pad x)).length).getD 0, 0, (x.map (·.outs.length)).getD 0⟩
def hdF (h : Hd W) (x : Option FixedLane.Sc) : WalletRules.Form := secF x h.As.length ((bodyC cf.d.P).enc { toHd := h, x := 0, fee := 0, pairs := .replicate h.n.toNat (.z, .z), cmF := .z }).length
def Pl.fee0 (p : Pl) : Nat := match p.plan with | some _ => min p.cap (Relay.feeAt cf.m p.u 1) | none => (p.sec.map secFee).getD 0
def Pl.last (p : Pl) (a : Nat) : Nat := (p.plan.toList.map (fun _ => cf.d.hs.exp (cf.d.P.x a)) ++ p.sec.toList.map fun (x : FixedLane.Sc) => x.exp - 1).foldl min (if p.till = 0 then 2 ^ 64 else p.till)
def Pl.retry (p : Pl) (fee : Nat) (cs : List Nat) (l sent a : Nat) : ConsentProgram.Try := match WalletRules.retry cf.m p.u p.cap fee cs l sent (p.last cf a) with
  | .wait => .wait | .resend => .resend | .bump y => .bump y | .stop => .stop
/-- the last anchor counts while a form on its index may leave -/
def kept (l : Nat) (pv : Option (Nat × Bool)) : Option (Nat × Bool) := pv.filter fun y => l + 6 ≤ cf.d.hs.exp (cf.d.P.x y.1)
def Pl.aim (l : Nat) (p : Pl) (pv : Option (Nat × Bool)) : Nat := if p.plan.isNone then l else HostTiming.targetT cf.d.P cf.d.hs cf.life (fun _ => false) l p.till (kept cf l pv)
def Pl.leave (l : Nat) (p : Pl) (pv : Option (Nat × Bool)) (a : Nat) : Bool := WalletRules.lives l (p.last cf a) && (p.plan.isNone || HostTiming.leaveT cf.d.P cf.d.hs cf.life (fun _ => false) l p.till (kept cf l pv) a)
def Pl.redo (p : Pl) (f : Nat) : Option Act := if p.plan.isNone && p.act.kind == .lane then some { p.act with fee := f, only := p.ins cf, again := true } else none
def Pl.same (p : Pl) (x : Act) : Act := { x with only := p.ins cf }      -- a retry on the inputs first shown
/-- the same payment -/
def Act.core (x : Act) := (x.acct, x.kind, x.to, x.outs, x.own, [x.amt, x.cap, x.life, x.late, x.last, x.self], x.deleg, x.src)
def Pl.eqv (p : Pl) (x : Act) : Bool := p.act.core == x.core
/-! Inputs: the oldest worth its fee if the rest then covers, the largest, until the act is covered; small notes fill void places. -/
def Act.coins (x : Act) : Bool := x.kind == .deposit || x.kind == .lane
def Act.pool (x : Act) : Nat := (x.to.map (·.2.1)).sum + x.own.sum
def Act.span (x : Act) (l : Nat) : Nat × Nat := if x.life = 0 then (0, l) else (HostTiming.plan cf.d.P cf.life l x.life).getD (0, 0)
def Act.mine (x : Act) (n : Nt) : Bool := n.acct == x.acct && (x.only.isEmpty || x.only.contains (n.id cf.d)) &&
  match n with | .note .. => !x.coins && 0 < n.v | .coin .. => x.coins && (!x.only.isEmpty || 5 * cf.m * cf.th < n.v)
def Act.ok (x : Act) (l : Nat) (n : Nt) (born : Nat) : Bool := x.mine cf n &&
  match n with | .note .. => HostTiming.ripeG cf.d.P (born - 1) (min l (x.span cf l).2) | .coin _ e => born + 9 ≤ l && (!e.cb || e.ht + 100 ≤ 1 + l)
def Conf.z : Nat := max FixedLane.prim.v0 (5 * cf.m * cf.th + 1)      -- the least change that can be spent
def Act.all (x : Act) : Bool := x.kind != .deposit && x.amt != 0      -- the user names the value spent
def Act.covered (x : Act) (v : Nat) (c := 64) : Bool := let o := Lane.vO x.outs; let z := cf.z; if x.all then x.amt ≤ v else match x.kind with
  | .deposit => v == x.amt + o || x.amt + o + z ≤ v | .lane => let u := cf.m * max (x.outs.length + 1) (5 * c * cf.th); o + min x.cap (4 * u) + z ≤ v || o + u ≤ v && v ≤ o + min x.cap (16 * cf.m * c * cf.th)
  | _ => x.pool + o + min x.cap (4 * cf.m * max c (max x.outs.length cf.th)) ≤ v      -- c: cells, or coins
def Act.fits (x : Act) (l : Nat) (s : List (Nt × Nat)) : Bool := let c (i : Nat) := Vs.cells (cf.at l).P i (x.to.length + x.own.length)
  (s.length ≤ 1 || !x.only.isEmpty || !x.covered cf (s.tail.map (·.1.v)).sum (if x.coins then s.length - 1 else c (s.length - 1)) || !x.coins && !x.all && c s.length == c (s.length - 1) && s.head?.all (·.1.v ≤ x.cap)) && (!x.all || (s.map (·.1.v)).sum ≤ x.amt) &&
  if x.coins then s.length ≤ 3 && s.length * cf.th ≤ 14 else c s.length ≤ 22 && (netK cf.d).fitsH (s.map (·.2)) l
/-- n first, then the largest, as pick takes them: the act is covered -/
def Act.lead (x : Act) (l : Nat) (c : List (Nt × Nat)) (n : Nt × Nat) : Bool :=
  let s := (c.mergeSort (·.1.v ≥ ·.1.v)).foldl (fun s e => if s.length < x.most && x.fits cf l (e :: s) && e.1.id cf.d != n.1.id cf.d then s ++ [e] else s) [n]
  x.fits cf l [n] && x.covered cf (s.map (·.1.v)).sum (if x.coins then s.length else Vs.cells (cf.at l).P s.length (x.to.length + x.own.length))
/-- c: the candidates, oldest first -/
def Act.key (x : Act) (l : Nat) (c : List (Nt × Nat)) (n : Nt × Nat) : Option Nat := some (if x.oldest then n.2 else
  if !x.all && (c.find? (4 * cf.m < ·.1.v)).any (fun y => (y.2 == n.2 && y.1.v == n.1.v) && y.1.id cf.d == n.1.id cf.d) && x.lead cf l c n then 0 else 2 ^ 64 - n.1.v)
/-! Build. -/
def draftL (a : AK) (x : Act) (es : List (Lane.Ent Nat)) (y exp chg : Nat) (co : W) : FixedLane.Sc := let v := a.lane cf.d
  v.draft FixedLane.prim es (x.outs ++ if chg = 0 then [] else [v.addr FixedLane.prim ((hh "lane-change" [.ofNat v.kt, co, b3 (enc (x, es, y))]).toNat % 2 ^ 96) chg]) exp (.range cf.th)
/-- one order for one set: the first id names the act -/
def coinsOf (ins : List Nt) : List (Lane.Ent Nat) := (ins.filterMap fun | .coin _ e => some e | _ => none).mergeSort (·.id ≤ ·.id)
def payable (x : FixedLane.Sc) : Bool := FixedLane.small x && x.outs.all fun q => 0 < q.v && (q.kind == 0 || FixedLane.prim.v0 ≤ q.v)
/-- t places by the coin, if the signer needs them before Build -/
def whoOf (a : AK) (d : Dial) (pl : List Nat) (co : W) : Option (List Nat) := if d.eo || d.sp != 0 && d.sp < a.t then
  some ((pl.eraseDups.mergeSort fun i j => let f (i : Nat) := (hh "who" [a.vr, co, .ofNat i]).a; f i ≤ f j).take a.t).mergeSort else none
/-- the fresh word names the whole request: one plan a coin key -/
def reqW (l : Nat) (x : Act) (ins : List Nt) (pl : List Nat) (co : W) : W := b3 (enc (co, l, x, ins, pl))
/-- the request to the memo's Build -/
structure Bq where (V : Vs W) (e : Nat) (r : PS.Ask W) (os : List U) (sec : Option FixedLane.Sc) (quo : Option (List Nat)) (u : Nat)
def ask (a : AK) (l : Nat) (x : Act) (ins : List Nt) (pl : List Nat) (co : W) : Option Bq := do
  let d := cf.at l; let T := cf.tb.tab; let ns := ins.filterMap fun | .note i j n => some ((i, j), n) | _ => none; let es := coinsOf ins
  let tl := (x.span cf l).1; let o := Lane.vO x.outs; let amt := if x.coins then x.amt else 0
  let sec := if es.isEmpty && o == 0 then none else some (draftL cf a x es (l + 1) (if tl = 0 then TransparentLane.expExit FixedLane.cz (l + 1) else tl + 1) (Lane.vE es - amt - o) co)
  let to ← x.to.mapM fun y => (DefaultFormat.getPub d.o d.P T y.1).map (·, y.2); let V := (to.head?.map (·.1.1)).getD (prefV T d.P.branch 0)
  let quo := if ns.isEmpty then none else whoOf a d pl co; let w := if d.sp != 0 && d.sp < a.t then Relay.up a.t d.sp else 0
  let c := max w (Vs.cells d.P ns.length (to.length + x.own.length)); let pub : Int := if x.coins then - (amt : Int) else o; let coin := (es.head?.map (·.id)).getD 0; let ln := (sec.map dig).getD .z
  let f := hdF cf ⟨.ofNat (d.P.C * c), .replicate c .z, 0, d.P.branch, .ofNat tl, coin, ln, .replicate (3 + (V.s.wide + (d.cc d.P.branch).toNat) * c) .z⟩ sec; let cap := min x.cap (WalletRules.cap cf.m f)
  let tot := (ns.map (·.2.v.toNat)).sum + amt; let out := x.pool + pub.toNat + cap
  guard (WalletRules.fee cf.m f ≤ cap && out ≤ tot && tot < 2 ^ 64 && f.u ≤ 64 && sec.all payable && (!x.coins || x.covered cf (Lane.vE es)) && quo.all (·.length == a.t) && x.to.all (·.2.2.length ≤ V.s.t))
  pure ⟨V, (l - 1) / d.P.E, ⟨ns, to.map fun y => (y.1.2, .ofNat y.2.1, y.2.2 ++ .replicate (V.s.t - y.2.2.length) .z), pub, .ofNat cap, .ofNat (tot - out), { coin, till := tl }, ln, reqW l x ins pl co⟩, x.own.map .ofNat, sec, quo, f.u⟩
/-- the host's own reading of what the screen will show -/
def Bq.shows (b : Bq) (a : AK) (l : Nat) (x : Act) (h : Hd W) (ys : List (ChainCircuits.Payee W)) : Bool := let d := cf.at l; let sh := x.kind == .deposit
  (h.memo.head? == some (b.V.s.par d.o) && getYV d.o (ys.flatMap (b.V.s.putY d.o)) b.V == some ys && h.branch == d.P.branch && h.lane == b.r.lane && toInt h.vbal == b.r.pub) &&
  (h.As.length ≤ max (Vs.cells d.P (if sh then 0 else x.most) (x.to.length + x.own.length)) (if cf.n == 1 then 0 else cf.t) && (TransparentLane.reads FixedLane.cz).surplus d.o d.P h (b.sec.map (l + 1, false, ·)) == some 0 &&
    x.to.all (·.2.1 < 2 ^ 63) && if b.r.ext.till = 0 then d.P.win != 0 && b.e + d.P.win.toNat < x.last else x.last == 0 && b.r.ext.till ≤ x.late) &&
  (b.r.ins.all (fun y => y.2.pk == (a.pk d y.1.2).pk d.o d.P) && b.r.to.all (·.1.pk != zero d.o) && (sh || !b.r.ins.isEmpty && b.r.ext.coin == 0)) &&
  (b.sec.isSome == (sh || !x.outs.isEmpty) && b.sec.all fun s => s.ins.isEmpty == !sh && (sh || s.vin == 0) && s.vin + b.r.pub == Lane.vO s.outs)
def ccIdeal (d : Dial) (_ : Ora) (_ : AK) (p : Plan W) (_ : List Nat) : List W := (List.range p.q.hd.As.length).map fun i => ccI (itemG d.o (p.q.hd.spub d.o d.P i))
def buildPlan (cc : Dial → Ora → AK → Plan W → List Nat → List W) (o : Ora) (k : Ks) (l : Nat) (x : Act) (ins : List Nt) (pl : List Nat) (co : W) : Option Pl := do
  let a ← k[x.acct]?; let es := coinsOf ins
  guard (!ins.isEmpty && ins.all (x.mine cf) && (ins.length ≤ 64 && x.outs.all (fun q => q.kind ≤ 1 && q.d < 2 ^ 96 && q.v < 2 ^ 63) && x.only.all (ins.map (·.id cf.d)).contains && if x.all then (ins.map (·.v)).sum == x.amt else x.kind == .deposit || !x.to.isEmpty || !x.outs.isEmpty))
  if x.kind == .lane then
    let mk (f : Nat) := draftL cf a x es (l + 1) (TransparentLane.expPay (l + 1)) (Lane.vE es - Lane.vO x.outs - f) co; let r := Lane.vE es - Lane.vO x.outs; let f := if x.fee = 0 then WalletRules.fee cf.m (secF (mk 0) 0 0) else x.fee
    let f := if f + cf.z ≤ r then f else r; let g := secF (mk f) 0 0      -- a rest too small for change is fee
    guard ((Lane.vO x.outs ≤ Lane.vE es && (x.fee == 0 || f == x.fee)) && x.to.isEmpty && x.own.isEmpty && f ≤ x.cap && WalletRules.feeOk cf.m g f && payable (mk f))
    pure ⟨x, none, [], mk f, es, l + 1, none, g.u, x.cap⟩
  else
    let b ← ask cf a l x ins pl co; let d := cf.at l
    let (p, ys) ← if d.sp != 0 && d.sp < a.t then DefaultFormat.buildW d.o d.P cf.au b.V low (fun _ => true) a.au a.vr b.e b.r b.os a.t d.sp (tight d.sp (sfn (b.quo.getD []))) else DefaultFormat.build d.o d.P cf.au b.V low (fun _ => true) a.au a.vr b.e b.r b.os
    let p := p.withMemo (p.q.hd.memo ++ if d.cc d.P.branch then cc d o a p (b.quo.getD [0]) else []); guard (b.shows cf a l x p.q.hd ys)
    pure ⟨x, p, ys.flatMap (b.V.s.putY d.o), b.sec, es, l + 1, b.quo, b.u, b.r.cap.toNat⟩
deriving instance DecidableEq for Lane.Leaf, Lane.Tri, Lane.In, TransparentLane.Sec, Draft, Plan, Act, Pl
/-- what nodes and relays test of a form alone -/
def relay (f : Fm cf.d) : Bool := let y := f.pack.bind (·.1.head?); let b := y.map (·.1); let B := b.bind (cf.tb.at? ·.branch)
  let u := WalletRules.Form.u ⟨(b.map (·.As.length)).getD 0, (b.bind fun b => B.map fun B => ((bodyC B.par).enc b).length).getD 0, (f.sec.map (TransparentLane.secC.enc · |>.length)).getD 0, 0, (f.sec.map (·.outs.length)).getD 0⟩
  (u ≤ 64 && cf.m * u ≤ (b.map (·.fee.toNat)).getD 0 + (f.sec.map fun x => (x.vin + (b.map (toInt ·.vbal)).getD 0 - Lane.vO x.outs).toNat).getD 0) &&
  y.all (fun y => B.any fun B => (y.1.As.length ≤ 22 && B.memo.any (·.1.shape B.par (if B.cc then y.1.toHd.rest else y.1.toHd))) && (y.1.leaves.length ≤ B.par.room && y.1.x.toNat == B.par.x y.2.1) &&
    (St.cks B.par (fun _ => 0) (⟨0, [], [], [y.2], (), []⟩ : St W Unit) y).all (·.2)) &&
  f.sec.all fun z => let w : TransparentLane.Wire Bytes := ⟨[], [z], 0, 0, [], 0, 0⟩; let lb := TransparentLane.wireM.enc (w, [])
    (z.ins.length ≤ 3 && z.outs.length ≤ 12 && (z.ins.map (·.tris.length)).sum ≤ 14) && (TransparentLane.decB FixedLane.prim.H (fun _ => 1) lb).any (·.free == [z]) && TransparentLane.capB FixedLane.prim.v0 w 0 lb.length
/-- size, cap and ends are those that any plan of this public class has -/
def Pl.plain (p : Pl) (f : Fm cf.d) : Bool := (f.pack.bind (·.1.head?)).all fun y => let b := y.1; let t := (p.act.span cf (p.y - 1)).1
  (p.u == WalletRules.Form.u ⟨b.As.length, ((bodyC cf.d.P).enc b).length, (f.sec.map (TransparentLane.secC.enc · |>.length)).getD 0, 0, (f.sec.map (·.outs.length)).getD 0⟩ && p.cap == min p.act.cap (4 * cf.m * p.u)) &&
  (p.till == t && p.sec.all (·.exp == if t = 0 then TransparentLane.expExit FixedLane.cz p.y else t + 1)) && ((DefaultFormat.all cf.tb.tab).find? (·.s.par cf.d.o == b.memo.headD .z)).any fun V => b.memo.length == 3 + (V.s.wide + (cf.d.cc b.branch).toNat) * b.As.length
/-- the form to come, with placeholders for words and signatures -/
def Pl.mock (p : Pl) : Fm cf.d := ⟨.z, p.plan.map fun y => ([({ toHd := y.q.hd, x := 0, fee := .ofNat (p.fee0 cf), pairs := (List.range y.q.hd.n.toNat).map fun i => (.ofNat (2 * i + 1), .ofNat (2 * i + 2)), cmF := .z }, 0, .z)], []), p.sec.map pad⟩
/-- spends what was picked, ends when the user allows, can be saved and relayed -/
def Pl.sane (p : Pl) (ins : List Nt) : Bool := (p.ins cf).isPerm (ins.map (·.id cf.d)) && (p.till != 0 && p.till ≤ p.act.late || p.plan.any (·.dr.x1.toNat < p.act.last)) && (p.sec.all (·.exp ≤ p.act.late + 1) && (dec (enc p) == some p && p.sec.all (fun s => !s.ins.isEmpty || s.exp ≤ p.y + FixedLane.cz.P.D) && relay cf (p.mock cf) && p.plain cf (p.mock cf)))
/-- passes the device test; the section's digest is defined and named -/
def Pl.firm (k : Ks) (p : Pl) : Bool := p.sec.all (fun s => (s.dig FixedLane.cz).isSome && s.exp != 0 && dig s != .z && p.plan.all (·.q.hd.lane == dig s)) && (p.plan.isSome || p.sec.any (!·.ins.isEmpty)) &&
  p.plan.all fun y => y.q.cells.any (·.x1 == y.dr.x1) && (y.q.lo == 0 && y.q.cells.length == y.q.hd.As.length) && (p.sec.isSome || y.q.hd.lane == .z) && k[p.act.acct]?.any fun a => (sign cf.d.o (cf.of y).P byWord (fun _ _ => true) a.au y.q).isSome
def Act.out (x : Act) : Int := match x.kind with | .deposit => -x.amt | .lane => 0 | _ => Lane.vO x.outs
def Act.lines (x : Act) : List (W × Nat × List W) := x.to.map fun t => let g := cf.tb.rows.findSome? (DefaultFormat.getPub cf.d.o ·.par cf.tb.tab t.1)
  ((g.map fun y => y.1.s.fp cf.d.o y.2).getD .z, t.2.1, t.2.2 ++ .replicate ((g.map (·.1.s.t)).getD 0 - t.2.2.length) .z)
/-- a payee in common -/
def Pl.kin (p : Pl) (x : Act) : Bool := (x.lines cf).any (((p.act.lines cf).map (·.1)).contains ·.1) || (x.outs.drop x.self).any fun q => (p.act.outs.drop p.act.self).any fun r => (q.kind, q.d, q.w) == (r.kind, r.d, r.w)
/-- the pages of the outputs, as the device will draw them, but for the mark kept -/
def pagesOf (a : AK) (p : Pl) (q : SReq W) (P : Par) : Option (List (Pg W)) := do
  let o := cf.d.o; let ys ← ((DefaultFormat.row cf.tb.tab q.hd.branch).find? fun V => q.hd.memo.head? == some (V.1.s.par o)).bind (getYV o p.ev ·.1)
  let ls ← chkK o P cf.tb.tab ys [] a.au a.vr ⟨q, [], none, p.sec.any (!·.ins.isEmpty)⟩
  ((FReq.lines o P ⟨q, [], none, false⟩ (ls.map ({ · with kept := false }))).mapM (ChainCircuits.pageK o P ys)).map (·.flatten)
/-- the screen will say the act -/
def Pl.says (k : Ks) (p : Pl) : Bool := k[p.act.acct]?.any fun a => let x := p.act; let o := cf.d.o; let vb := (p.plan.map (toInt ·.q.hd.vbal)).getD 0
  let rest := (p.sec.map fun s => (s.vin + vb - Lane.vO s.outs).toNat).getD 0
  ((x.own.countP (· != 0) ≤ 2 && p.sec.all (·.outs.length ≤ x.outs.length - x.self + 2)) && (p.sec.toList.flatMap (·.outs.filter (a.zk.isEmpty || !(a.lane cf.d).own FixedLane.prim ·))).isPerm (x.outs.drop x.self) && vb == x.out &&
    (!x.all || ((p.plan.map (sumV <| ·.q.acts true)).getD 0).toNat + (p.sec.map (·.vin)).getD 0 == x.amt) && (x.life != 40 || p.till != 0 && p.till ≤ p.y + 46)) &&
  match p.plan with
  | none => x.to.isEmpty && rest ≤ x.cap
  | some y => let F : FReq W := ⟨y.q, [], none, false⟩; (cf.tb.dev.find? (·.par.branch == y.q.hd.branch)).any fun B => (pagesOf cf a p y.q B.par).any fun g =>
      (((trips g).map fun z => (z.1, z.2.1.toNat, z.2.2)).isPerm (x.lines cf) && g.all (· matches .pg _) && g.countP (· matches .pg (.own ..)) ≤ x.own.length + 1) &&
      (F.fees.all (fun f => ((F.tail o B.par).1 - (f.2.2.1.toNat - f.2.2.2.toNat)).toNat + rest ≤ x.cap) && (y.q.display o B.par).rest == 0 && y.q.conds.isEmpty && y.q.cells.all (·.x1 == y.dr.x1))
def build (cc : Dial → Ora → AK → Plan W → List Nat → List W) (o : Ora) (k : Ks) (ch : List Bk) (x : Act) (ins : List Nt) (pl : List Nat) (co : W) : Option Pl :=
  ((buildPlan cf cc o k ch.length x ins pl co).filter fun p => p.firm cf k && (p.says cf k && p.plan.all (ownHd cf k ·.q.hd))).filter (·.sane cf ins)
/-! Forms. -/
def signedL (a : AK) (p : Pl) (sg : List (Nat × Sg)) (x : FixedLane.Sc) : Option FixedLane.Sc :=
  some (TransparentLane.fill FixedLane.prim ((a.lane cf.d).draft FixedLane.prim p.ents x.outs x.exp ((sg.map (·.1)).mergeSort.take cf.th)) (sg.flatMap (·.2.ls.map fun g => (g.1, g.2.toList)))) |>.filter fun y =>
    y.head FixedLane.cz == x.head FixedLane.cz && y.ins.map (·.id) == x.ins.map (·.id) && p.plan.all (fun q => q.q.hd.lane == dig y) && (y.ins.all (·.tris.all (!·.ev.isEmpty)) && let v := (p.plan.map (toInt ·.q.hd.vbal)).getD 0
      (Lane.apply FixedLane.cz.P ⟨p.ents, v.toNat, 0, [], p.y, []⟩ (y.tx FixedLane.cz p.y (p.txid cf) v 0)).isSome)
def proveRun (hy : Hy) (o : Ora) (k : Ks) (ch : List Bk) (p : Pl) (sg : List (Nat × Sg)) (fee an : Nat) : Option (Fm cf.d) := do
  let a ← k[p.act.acct]?; let sec ← p.sec.mapM (signedL cf a p sg)
  match p.plan with
  | none => guard sec.isSome; pure ⟨(← ch[ch.length - an]?).anc, none, sec⟩
  | some y => let e := cf.of y; let h ← (hy e o ch an).filter (·.1.n == an); let w ← proveWith e.o e.P e.hs h.1 h.2.1 h.2.2 (fun _ => true) (fun j => (a.pk e j).nk) y [] fee
              pure ⟨h.1.word e.o e.P, some w, sec⟩
def prove (hy : Hy) (o : Ora) (k : Ks) (ch : List Bk) (p : Pl) (sg : List (Nat × Sg)) (fee an : Nat) : Option (Fm cf.d) := ((proveRun cf hy o k ch p sg fee an).filter (p.plain cf)).filter (relay cf)
def Fm.wire {d} (f : Fm d) (k : Pack W) (ev : ByteArray) : WPack := ⟨(netK d).printB [(k, b3 ev)], ev, k.flatMap fun y => f.sec.toList.map fun x => (y.1.m d.o d.P, enc x), (netK d).ancV k, .empty⟩
def bodyOf (d : Dial) (w : WPack) : Option (Body W) := [false, true].findSome? fun c => ((blkC (d.sel c).P).parse w.body.toList).bind fun z => ((z.1.flatMap (·.txs)).head?).filter (d.nb ·.branch == c)
def ancOfW (d : Dial) (w : WPack) : Nat × W := (((bodyOf d w).bind fun b => ((blkC (d.sel (d.nb b.branch)).P).parse w.body.toList).bind (·.1.flatMap (·.off) |>.head?)).getD 0, w.anc.headD .z)
def isF {d} (w : Wi) (f : Fm d) : Bool := match w, f.pack with
  | .inl w, some k => (enc w == enc (f.wire k.1 w.ev) && ([ancOfW d w] == k.1.map (·.2) && w.sec.head?.bind (dec ·.2) == f.sec)) && (bodyOf d w).toList == k.1.map (·.1) | .inr x, none => f.sec.any (fun s => s == x && dig s == dig x) | _, _ => false
def Fm.tab {d} (f : Fm d) : Tab (netK d).c := (f.pack.toList.flatMap (·.2.filterMap fun | .own a b => some (a, b) | _ => none)).reverse
/-- the delegate's job: the inputs of V, no signature -/
def jobF {d} (f : Fm d) : LaneIn := (f.pack.bind fun k => (lanesOf (netK d) ((restrict f.tab ((netK d).c.claims k.1).1).getD []) .empty (d.nk k.1)).head?).getD default
def Act.dg (x : Act) : Bool := x.deleg && !x.coins && cf.d.lim.two
/-- a mint goes to no delegate -/
def lend : Nt → Bool | .note _ j _ => !cf.tb.m.inner j | _ => true
/-- for logs: outputs (key, value, own index), the fee note last -/
def outsOf (k : Ks) (p : Pl) : List (Note W × Option Nat) := (k[p.act.acct]?.bind fun a => p.plan.map fun y => let T := cf.tb.tab; let e := cf.of y
  let b : Body W := { toHd := if e.cc e.P.branch then y.q.hd.rest else y.q.hd, x := 0, fee := 0, pairs := [], cmF := .z }
  let js := (DefaultFormat.all T).flatMap fun V => (V.s.mine e.o e.P a.au a.vr b.toHd).toList.map (·.1) ++ ((getYV e.o p.ev V).getD []).map (·.a.j)
  (y.outs ++ (y.q.chg e.o e.P).toList).map fun n => (n, js.find? fun j => (a.pk e j).pk e.o e.P == n.pk)).getD []
end WalletNet.PlanLaws
