import WalletGames.Syntax
import LedgerRules.SingleDevice
import LedgerRules.WalletRules
import LedgerRules.QuadSlotBytes
import HostLayer.BlockBodyReading
/-! The Net of the recursive design: byte node checkNode with its lane, branch table, the memo of DefaultMemo, the device screen. It reads no wallet program. -/
namespace LedgerRules.HushGames.OnceLinks
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane
deriving instance DecidableEq for LedgerRules.ChainCircuits.Wit, TransparentLane.Text, LedgerRules.ChainCircuits.Roster
structure Hdr where (par anc wtx lane : W4) (ht time : Nat) (rest : Bytes) deriving DecidableEq
/-- rowFrom: the first height of each row after the first; ev: a row's history evidence and rows a bundle; RX: relations; legal, work: the header chain's -/
structure Setup : Type 1 where
  (net : Prim) (o : Ops W4) (T : Table W4) (b0 : Branch W4) (rowFrom : List Nat) (Hs : Hist) (ev : Nat → Hist × (List Nat → Nat → Bool)) (L : Lim) (c : Cf W4 Bytes)
  (KG : W4 → W4) (ask : W4 → W4 × W4) (RX : Branch W4 → Hist → Fact W4 → Wit W4 → Option (Sigs W4))
  (gen : W4) (hid : Hdr → W4) (legal : List Hdr → Hdr → Bool) (work : Hdr → Nat) (m fin cells : Nat) (hh : String → List W4 → W4) (canon : Hdr → Bool)      -- hh: the host's own hash; canon: the fields are those that rest (the bytes) spells; legal: work apart
variable (S : Setup)
def row (n : Nat) : Nat := S.rowFrom.countP (· ≤ n)
def br (n : Nat) : Branch W4 := S.T.rows.getD (row S n) S.b0
@[reducible] def hs (n : Nat) : Hist := let G := (S.ev (row S n)).1; { S.Hs with shape := G.shape, chk := G.chk, build := G.build, cap := G.cap, start := G.start }
def rel (n : Nat) : Fact W4 → Wit W4 → Option (Sigs W4) := let b := br S n; match b.au with
  | .sc => R S.o b.par (hs S n) (quorum b.r b.d 1) | .spread => RS S.o b.par (hs S n) b.r b.d 1 | _ => S.RX b (hs S n)
abbrev Blk := Hdr × Bytes × Bytes      -- header, pool bytes, lane bytes
abbrev Tb := List (Fact W4 × Wit W4)
abbrev State := St W4 (S.Hs.S W4) × (laneNet S.net S.o S.c).S
def next (s : State S) (b : Blk) := (checkNode (br S s.1.n).par S.o (hs S s.1.n) S.L (laneNet S.net S.o S.c) (fun _ _ => true) s ((b.1.anc, b.1.wtx), b.1.lane) b.2.2 b.2.1).toOption
def state : List Blk → State S | [] => (genesis S.o S.b0.par S.Hs, (laneNet S.net S.o S.c).init) | b :: c => ((next S (state c) b).map (·.1)).getD (state c)
def proved (n : Nat) (t : Tb) (k : Pack W4) : Option (Sigs W4) := if (br S n).cc && !k.all (·.1.full (br S n).par) then none else
  ((k.facts S.o (br S n).par).mapM fun f => (t.lookup f).bind (rel S n f)).map (·.flatten)
/-- (key, message) of every lane signature -/
def laneSigs (x : Lane.Tx Nat Bytes) : Sigs W4 := let P := S.c.P; x.ins.flatMap fun i =>
  ((Lane.hMu P x.eff).bind fun mu => (P.h Lane.tLf (Lane.leafWords P i.leaf)).bind (P.h Lane.tMsg [mu, ·])).toList.flatMap fun g =>
    (i.tris.filter fun q => !P.isLock q.alg).map fun q => (.ofNat q.key, .ofNat g)
def ok (c : List Blk) (b : Blk) (t : Tb) : Option (Sigs W4) := do
  let s := state S c; let n := c.length
  guard (b.1.ht == n && b.1.par == (c.head?.map (S.hid ·.1)).getD S.gen && S.legal (c.map (·.1)) b.1)
  let r ← next S s b; let w ← S.c.dec (cutG b.2.2).1
  pure ((← r.2.1.mapM (proved S n t)).flatten ++ (txs S.c w (r.2.1.heads S.o (br S n).par)).flatMap (laneSigs S))
/-- a bundle, a section (height, coinbase?), or both -/
structure Tx where (id : W4) (body : Option (Body W4)) (sec : Option (Nat × Bool × Sec Bytes))
def Tx.pub (x : Tx) : Int := (x.body.map (toInt ·.vbal)).getD 0
def Tx.rows (x : Tx) : List (Nat × Lane.Out Nat) := x.sec.toList.flatMap fun z => idsX S.c (z, x.id, x.pub)
def Tx.ins (x : Tx) : List Nat := x.sec.toList.flatMap (·.2.2.ins.map (·.id))
def bodies (b : Blk) : List (Body W4) := ((blkC (br S b.1.ht).par).parse b.2.1).toList.flatMap (·.1.flatMap (·.txs))
/-- makers before spenders -/
def order : Nat → List Tx → List Tx
  | 0, l => l | f + 1, l => match Lane.pick (fun x => x.ins.all fun i => l.all (·.rows S |>.all (·.1 != i))) l with | some y => y.1 :: order f y.2 | none => l
def txsOf (b : Blk) : List Tx := let r := readB S.c (cutG b.2.2).1
  let l := ((bodies S b).zip r.1).map (fun z => ⟨z.1.m S.o S.b0.par, z.1, z.2⟩) ++ r.2.map fun z => ⟨(TransparentLane.reads S.c).dig z, none, z⟩
  order S l.length l
structure Key where (au vr : W4) (t : Nat) (z : Option Text) deriving DecidableEq
def Key.coin (k : Key) (q : Lane.Out Nat) : Bool := k.z.any fun z => (view S.net S.o z k.vr).own S.net q
def Key.mint (k : Key) (i : Nat) (q : Lane.Out Nat) := (S.T.m.minted S.o S.b0.par k.au k.vr (q.d + 2 ^ 96 * q.kind, i, .ofNat q.w, .ofNat q.v)).filter fun _ => q.kind == 1
/-- the name of a lane or mint address (kind, d, w) -/
def lfp (q : Lane.Out Nat) : W4 := .ofNat (hN S.net Lane.tOut [q.kind, 0, q.d, q.w])
def toL (q : Lane.Out Nat) : To W4 := (lfp S q, q.v, [])
def ded {α} (f : α → W4) : List α → List α | [] => [] | a :: l => a :: (ded f l).filter (f · != f a)
/-- DefaultFormat.found of one tx, every version, by the row of the block; value 0 is never credited -/
def notes (k : Key) (n : Nat) (x : Tx) : List (Got W4) := let P := (br S n).par
  let a := x.body.toList.flatMap fun b => ((DefaultFormat.all S.T.tab).flatMap (·.scan S.o P k.au k.vr b)).eraseDups.filter fun y =>
    y.nt.pk == (pakV S.o k.au k.vr y.j).pk S.o P && b.leaves.contains (y.nt.cm S.o)
  let m := (x.rows S).filterMap fun y => ((k.mint S y.1 y.2).filter fun _ => isMint y.2).map ({ · with fp := lfp S y.2 })
  ded (·.nt.cm S.o) ((a ++ m).filter (·.nt.v != 0))
def nfIn (k : Key) (y : Got W4) (l : List (Body W4)) : Bool := hitK S.o S.b0.par S.Hs (pakV S.o k.au k.vr y.j) [l.map (·, 0, .z)] y.nt
/-- kind: 0 a note, 1 a lane coin, 2 a lane coin of a coinbase -/
def made (k : Key) (c : List Blk) (_ : Blk) (x : Tx) : List (Item W4) :=
  ((notes S k c.length x).filter (!nfIn S k · (c.flatMap (bodies S)))).map (fun y => ⟨y.nt.cm S.o, (y.fp, y.nt.v.toNat, if y.j < 2 ^ 127 then y.text else []), 0⟩) ++
  ((x.rows S).filter (k.coin S ·.2)).map fun y => ⟨.ofNat y.1, toL S y.2, if x.sec.any (·.2.1) then 2 else 1⟩
def hit (k : Key) (c : List Blk) (b : Blk) (x : Tx) (i : Item W4) : Bool := if i.kind != 0 then x.ins.contains i.id.toNat else
  x.body.any fun t => (b :: c).any fun a => (txsOf S a).any fun u => (notes S k a.1.ht u).any fun y => y.nt.cm S.o == i.id && nfIn S k y [t]
/-! Keys -/
def KL : W4 → W4 × W4 := leafK S.o S.KG S.ask S.b0.alg
def sd (s : W4) : W4 := acctSeed S.net s.toNat
def one (s : W4) (i : Nat) : Key := match enrol1 S.o S.b0.par (KL S) S.b0.d (sd S s) i with
  | some y => ⟨y.1.avk S.o S.b0.d (sd S s), y.1.view S.o (sd S s), 1, single S.net s.toNat (S.o.num i)⟩ | none => ⟨.z, .z, 1, none⟩
def many (r : Roster W4 × Option Text) : Key := ⟨(r.1.quo S.o).au S.o S.b0.d, r.1.vr S.o, r.1.t.toNat, r.2.filter fun z => r.1.lz != .z && z.lz S.net == r.1.lz⟩
/-- key seeds; lane labels (texts with no time-locked leaf) -/
def seeds (s : W4) (ls : List W4) : List W4 := (List.range S.T.cap).map (fun i : Nat => sub S.o (sd S s) 0 [S.o.num i]) ++ ls.map (sub S.o (sd S s) 1 [·])
def labs (ls : List W4) : List Nat := let r := List.range (2 ^ S.b0.d + 1)
  (List.range S.T.cap).map (fun i : Nat => lab S.net (S.o.num i) [1, 1, 0, 0, 1]) ++ ls.flatMap fun l => r.flatMap fun t => r.map (lab S.net l [1, t, 0, 0, ·])
def mine (s : W4) (ls : List W4) (v : W4) : Bool := (seeds S s ls).any (fun u => (KL S u).1 == v || (KL S u).2 == v) || (labs S ls).any (pkOf S.net s.toNat · == v.toNat)
/-- the message is the card, field by field -/
def mac (s : W4) : List W4 → W4 | [a, l, t, n, p, r, v, k, z] => Card.tag S.o S.b0.d (sd S s) ⟨a != .z, l, t.a, n.toNat, p.toNat, r, v, k, z⟩ | _ => sd S s
def secret (s : W4) (ls : List W4) : List W4 := s :: sd S s :: sub S.o (sd S s) 3 [] :: (seeds S s ls).flatMap (fun u => [u, key S.o u 5 S.b0.alg, (S.ask u).1, (S.ask u).2]) ++
  (labs S ls).flatMap fun l => [0, 1].flatMap fun i => let x := hN S.net 84 [s.toNat, l, 1, i]; [.ofNat x, .ofNat (x % 2 ^ 128)]
def viewW (k : Key) : List W4 := k.vr :: [3, 7, 8].map (key S.o k.vr · 0) ++ (S.T.m :: (DefaultFormat.all S.T.tab).map (·.s)).flatMap fun X => [0, 1, 2].map (X.key S.o k.vr · 0)
/-! Address strings: putA, or (kind, d, w) -/
def outOf : List W4 → Option (Lane.Out Nat) | [k, d, w] => some ⟨k.toNat, 1, d.toNat, w.toNat⟩ | _ => none
def adrOf (l : List W4) : Option (Vs W4 × Adr W4) := S.T.rows.findSome? (DefaultFormat.getPub S.o ·.par S.T.tab l)
def fpOf (l : List W4) : W4 := ((outOf l).map (lfp S) <|> (adrOf S l).map fun y => y.1.s.fp S.o y.2).getD .z
def owns (k : Key) (l : List W4) : Bool := (outOf l).any (fun q => q.d < 2 ^ 96 && (k.coin S q || (k.mint S 0 q).isSome)) || (adrOf S l).any fun y =>
  y.2 == match y.1 with | .inl X => X.adr S.o S.b0.par k.au k.vr y.2.j | .inr X => X.adr S.o S.b0.par k.au k.vr y.2.j
def cur (n : Nat) (l : List W4) : Bool := (outOf l).any (fun q => q.kind ≤ 1 && q.d < 2 ^ 96) || (DefaultFormat.getPub S.o (br S n).par S.T.tab l).isSome
/-! Pages: the screen and the address string that it draws -/
def page (ps : List (Pg W4)) (t : Title) : List (W4 × List Int) := ps.filterMap fun | .inf u w l => if u == t then some (w, l) else none | _ => none
def laneTo (y : TransparentLane.Scr × Bytes) : List (To W4) := y.1.named.map (toL S) ++ if y.2 = [] then [] else [(.z, 0, toWords y.2)]
def plain (t n : Nat) (l : List W4) : Bool := l == [] || l == [1, t, 0, 0, n].map .ofNat
def read (x : SingleDevice.Screen × List W4) : Option (Scr W4) := let s := x.1
  let ln (y : TransparentLane.Scr × Bytes) := 1 ≤ y.1.exp && 0 ≤ y.1.rest && y.1.leaf.all (·.2 == 0)
  match s.kind, s.pages, s.lane with
  | 0, .pg (.acct a lb _ n) :: ps, l => match page ps .fee, page ps .pub, page ps .life, page ps .range, page ps .keys with
    | [(_, [w, cap, t])], [(g, v :: y :: u)], [(_, [e, x1])], [(_, [sp, _, lo, hi, k, r])], [(_, ks)] =>
      if s.head != [] && v == y && l.all ln && u.all (· == (l.map (·.1.rest)).getD 0) && (l.isSome || g == .z && v == 0) && (trips ps).all (·.2.2 != []) &&
        ps.countP (fun | .pg (.to ..) | .pg (.acct ..) => true | _ => false) == (trips ps).length then
      some (.pay { src := a, to := (trips ps).map (fun z => (z.1, z.2.1.toNat, z.2.2)) ++ l.toList.flatMap (laneTo S), out := v, name := s.head, lab := (n == 1, if n == 1 then lb else a), total := sp.toNat + (l.map (·.1.vin)).getD 0, cap := (t - (w - cap)).toNat + (l.map (·.1.rest.toNat)).getD 0
                   till := ((if e = 0 then [] else [e.toNat]) ++ l.toList.map fun y : TransparentLane.Scr × Bytes => y.1.exp - 1).foldl min (S.Hs.exp x1.toNat) }
        (ps.countP (fun | .pg (.own ..) => true | _ => false) - 2 + r.natAbs + lo.natAbs + (k - hi).natAbs + ([.share, .gift, .held, .addr].flatMap (page ps)).length + ks.countP fun i : Int => i != -1 && (n != 1 || i != lb.toNat))) else none
    | _, _, _, _, _ => none
  | 1, [.pg (.acct a lb _ n)], some y => if s.head != [] && ln y then some (.pay { src := a, to := laneTo S y, out := 0, name := s.head, lab := (n == 1, if n == 1 then lb else a), total := y.1.vin, cap := y.1.rest.toNat, till := y.1.exp - 1 } 0) else none
  | 2, [.pg (.acct a lb _ n), .inf .addr f []], none => some (.addr a f x.2 (n == 1, if n == 1 then lb else a))
  | 3, [.pg (.acct a lb _ n)], none => let l := s.told.map W4.ofNat; some (.addr a (fpOf S l) l (n == 1, if n == 1 then lb else a))
  | 4, [.pg (.acct a lb _ n)], none => match s.told with | [0, 0, d, w] => let l := [0, d, w].map W4.ofNat; some (.addr a (fpOf S l) l (n == 1, if n == 1 then lb else a)) | _ => none
  | 5, [.pg (.acct a ..)], none => some (.view a)
  | 6, [], none | 7, [], none => s.head.head?.map .part
  | 8, [.pg (.acct a l 1 1)], none => some (.one l.toNat a)
  | 9, [.pg (.acct a l t n)], none => if plain t n ((s.head.drop 3).take 5) then some (.enrol l a t n) else none
  | _, _, _ => none
/-! Forms: one bundle with its witnesses, its section, the clear memo -/
structure Form where (y : Option (Body W4 × Nat × W4)) (tb : Tb) (sec : Option (Sec Bytes)) (mm : List Bytes) (co : List W4)      -- co: a prover's coin, a fact
def Form.tx (f : Form) : Tx := ⟨(f.y.map (·.1.m S.o S.b0.par)).getD ((f.sec.map (·.head S.c |>.1)).getD .z), f.y.map (·.1), f.sec.map (0, false, ·)⟩
def Form.fee (f : Form) : Nat := (f.y.map (·.1.fee.toNat)).getD 0 + (f.sec.map fun x => (x.vin + (f.tx S).pub - Lane.vO x.outs).toNat).getD 0
def Tx.u (x : Tx) : Nat := WalletRules.Form.u ⟨(x.body.map (·.As.length)).getD 0, (x.body.map fun b => ((bodyC ((S.T.at? b.branch).getD S.b0).par).enc b).length).getD 0,
  (x.sec.map fun z => (TransparentLane.secC.enc z.2.2).length).getD 0, 0, (x.sec.map (·.2.2.outs.length)).getD 0⟩
def takes (c : List Blk) (f : Form) : Option (Sigs W4) := do
  let s := state S c; let n := c.length; let b := br S n; let k := f.y.toList; let u := s.2.1; let x := f.tx S
  guard ((apply S.o b.par (hs S n) s.1 [k]).toBool && (admitF S.net S.c u (ChainCircuits.Blk.heads S.o b.par [k]).head? f.sec f.mm).isSome && f.co.length == f.tb.length && x.u S ≤ 64 && S.m * x.u S ≤ f.fee S &&
    k.all (fun y => y.1.As.length ≤ S.cells && b.memo.any (·.1.shape b.par (if b.cc then y.1.toHd.rest else y.1.toHd))) &&
    f.sec.all fun z => z.ins.length ≤ 3 && z.outs.length ≤ 12 && (z.ins.map (·.tris.length)).sum ≤ 14)
  pure ((← proved S n f.tb k) ++ f.sec.toList.flatMap fun z => laneSigs S (z.tx S.c u.ht x.id x.pub 0))
def full (b : Blk) : Bool := 436 < ((((txsOf S b).filter (·.sec.all (!·.2.1))).map (·.u S)).sum)
/-- actions in use, with their witnesses -/
def Form.pos (f : Form) : List ((Bool × W4 × W4) × W4 × Pos W4 U Bool) := f.tb.flatMap fun
  | (.v x, .v _ w) => if f.y.any (·.1.As.contains x.A) then ((x.g.zip w.pos).filter (·.1.1)).map fun q => (q.1, w.rho, q.2) else [] | _ => []
def Form.spends (f : Form) : List W4 := ((f.pos.filter (·.2.2.sp)).map fun q => q.2.2.cm (val S.o) S.b0.par q.2.1).eraseDups ++ (f.tx S).ins.map .ofNat
def Form.coins (f : Form) : List W4 := f.y.toList.flatMap (fun y => y.1.cmF :: y.1.As ++ y.1.memo.tail) ++ f.pos.flatMap fun q => q.2.2.z :: if q.2.2.sp then [] else [q.1.2.1, q.1.2.2, q.2.2.f]
def Form.count (f : Form) : List Nat := f.y.toList.flatMap (fun y => [y.1.As.length, (y.1.memo.headD .z).toNat]) ++ f.sec.toList.flatMap fun z => [z.ins.length, z.outs.length, (TransparentLane.secC.enc z).length]
def Form.shape (f : Form) : List Nat := f.fee S :: f.y.toList.flatMap (fun y => [y.2.1, y.1.till.toNat, y.1.x.toNat, y.1.n.toNat, y.1.memo.length, y.1.branch.toNat]) ++ f.sec.toList.map (·.exp)
/-- These inputs pay x at length l: strings current and of one version, sizes relayed, change spendable. Units are bounded from above. -/
def can (k : Key) (l : Nat) (ins : List (Item W4 × Nat)) (x : Pay W4) (lane : Bool) : Bool := let b := br S l; let j := ins.length; let v := (ins.map (·.1.to.2.1)).sum
  let str (t : To W4) := x.strs.find? fun s => fpOf S s == t.1 && cur S l s; let (lo, po) := x.to.partition (str · |>.any (·.length == 3))
  let sum (y : List (To W4)) := (y.map (·.2.1)).sum; let t := k.t; let z := max S.net.v0 (20 * S.m * t + 1); let free := lane && x.out == 0
  let c := if free then 0 else max (Vs.cells b.par (if lane then 0 else j) po.length) t
  let u := max c (max (lo.length + 1) (if lane then 5 * j * t + 1 else 1)); let fee := 4 * S.m * u
  0 < j && c ≤ S.cells && u ≤ 64 && fee ≤ x.cap && lo.length ≤ 11 && lo.all (fun y => y.2.2 == [] && S.net.v0 ≤ y.2.1 && (str y).all fun s => (outOf s).all (!k.coin S ·)) &&
  b.memo.any (fun V => po.all fun y => 0 < y.2.1 && y.2.2.length == V.1.s.t && ((str y).bind (adrOf S)).any (V.1.s.has ·.2.j)) &&
  if !lane then x.out == sum lo && sum x.to + fee ≤ v && [l, l + 39, l + 156].all ((S.ev (row S l)).2 (ins.map (·.2)))
  else j ≤ 3 && j * t ≤ 14 && if free then po == [] && sum lo + fee + z ≤ v else sum po + fee ≤ -x.out && sum lo + z - x.out ≤ v
def ripe (i : Item W4) (born l : Nat) : Bool := born + (if i.kind == 2 then 100 else if i.kind == 0 then 17 else 0) ≤ l
/-! What may fail -/
inductive Call | pool (t : Nat) (l : List W4) | lane (t : Nat) (l : List W4) | hdr (h : Hdr) | host (s : String) (l : List W4) | kg (s : W4) | ask (s : W4) (b : Bool)
  | lkg (a b : W4) | ek (v : Nat) (ik : W4) (j i : Nat) | kem (v : Nat) (s : W4 × W4) (m : W4) | kemD (v : Nat) (ik : W4) (j : Nat) (m ad : W4) deriving DecidableEq
def Call.ins : Call → List W4 | .pool _ l | .lane _ l | .host _ l => l | .hdr h => [h.par, h.anc, h.wtx, h.lane] | .kg s | .ask s _ | .ek _ s .. => [s] | _ => []
def Call.val : Call → Option W4
  | .ek v ik j i => (DefaultFormat.all S.T.tab)[v]?.bind (fun | .inl X => (X.ek (X.dk S.o ik j))[i]? | .inr X => (X.ek S.o ik j).tail[i]?)
  | .pool t l => S.o.H t l | .lane t l => S.net.H t l | .host s l => S.hh s l | .hdr h => S.hid h | .kg s => S.KG s
  | .ask s b => if b then (S.ask s).1 else (S.ask s).2 | .lkg a b => some (.ofNat (Codec.ofLE (S.net.keygen ((Codec.toLE 32 a.toNat).take 16) ((Codec.toLE 32 b.toNat).take 16)))) | _ => none
/-- pairs that count: headers among themselves; keys against keys and secrets. KG, ask, KEM use no such call of o (by inspection, not proved). -/
def Call.meet : Call → Call → Bool
  | .hdr _, .hdr _ | .host .., .host .. => true | .host .., _ | _, .host .. | .hdr _, _ | _, .hdr _ | .ek .., .ek .. => false
  | .kg _, .pool t _ | .pool t _, .kg _ => [DomainTagNumber.acc, DomainTagNumber.key, DomainTagNumber.tk, DomainTagNumber.sk, DomainTagNumber.vr].contains t
  | .pool t _, .pool u _ => !([t, u].contains DomainTagNumber.fin && [t, u].contains DomainTagNumber.nf) | _, _ => true
def Call.fails : Call → Bool
  | .kem v s m => (DefaultFormat.all S.T.tab)[v]?.any fun | .inl X => let e := X.enc (X.ek s) m; !(X.ok (X.ek s) && X.dec s e.1 == e.2 && X.re s e.1) | _ => false
  | .kemD v ik j m ad => j < 2 ^ 128 && (DefaultFormat.all S.T.tab)[v]?.any fun | .inr X => X.raw (X.sd S.o ik) ad (X.wrap j (X.ek S.o ik j) (X.mu m) ad) != (j, X.mu m) | _ => false
  | _ => false
/-- tags below 512; the tags of hQuad in their one form (opsQuad reads no more), fin on a listed ka -/
def Call.form (cs : List Call) : Call → Bool
  | .pool t l => t < 512 && if t = DomainTagNumber.leaf ∨ t = DomainTagNumber.quad then l.length == 4 else if t = DomainTagNumber.ka then l.length == 1 else
      if t = DomainTagNumber.record then l.length == 6 && l[1]?.all fun w => w.a.toNat < 2 ^ 24 && w.b.toNat < 2 ^ 24 && w.c < 256 && w.d == 0 else
      t != DomainTagNumber.fin || match l with | [k, j] => j.toNat < 2 ^ 64 && cs.any (fun | .pool u r => u == DomainTagNumber.ka && S.o.H u r == k | _ => false) | _ => false
  | .lane t _ => t < 512 | .hdr h => S.canon h
  | .lkg a b => [a, b].all fun x => cs.any fun | .lane u r => u == 300 && S.net.H u r == x | _ => false      -- listed secrets
  | _ => true
/-- a collision, a value below 2^128, a cycle of calls, a failed decapsulation -/
def clash (cs : List Call) : Prop := cs.all (·.form S cs) ∧
  ((∃ a ∈ cs, ∃ b ∈ cs, ∃ v, ¬ a = b ∧ a.meet b ∧ a.val S = some v ∧ b.val S = some v) ∨ (∃ a ∈ cs, a.meet (.lane 0 []) ∧ (a.val S).any (·.toNat < 2 ^ 128) ∨ a.fails S) ∨
   ∃ l ⊆ cs, l ≠ [] ∧ ∀ a ∈ l, ∃ b ∈ l, (b.val S).any a.ins.contains)
/-- asked of a setup; laws of KEM lengths, signer, evidence and codecs are the prover's premises, stated -/
structure Setup.Ok : Prop where
  tab : S.T.ok ∧ S.T.rows.head? = some S.b0 ∧ S.rowFrom.length + 1 = S.T.rows.length ∧ S.rowFrom.Pairwise (· < ·) ∧ S.T.cap = 8
  par : ∀ b ∈ S.T.rows, b.par.Ok ∧ let f (P : Par) := (P.lgE, P.L, P.lag, P.dI, P.dH, P.MAX, P.pid, P.vt.on); f b.par = f S.b0.par ∧ b.par.vt.on = false ∧ b.par.own = false
  lane : S.c.off = 0 ∧ S.c.P.h = hB S.net.H (fun _ => true) ∧ S.c.up = W4.toNat ∧ S.c.dn = W4.ofNat ∧ ∀ n, S.c.branch (1 + n) = (br S n).par.branch.toNat
  room : ∀ b l, S.b0.par.x (l + 64) ≤ (hs S l).cap → (S.ev (row S l)).2 [b] l
  young : ∀ r bs l, bs.length ≤ 64 → (∀ b ∈ bs, l ≤ b + S.b0.par.E) → (S.ev r).2 bs l      -- 64 notes of the last epoch fit
  time : ∀ (c : List Hdr) a x y t, c.length < 2 ^ 32 → t < 2 ^ 32 → (c.take 11).countP (t ≤ ·.time) ≤ 5 →      -- any words, any time above the median
    ∃ j < 8, ∃ r, S.legal c ⟨(c.head?.map S.hid).getD S.gen, a, x, y, c.length, t + j, r⟩
  can : (∀ c h, S.legal c h → S.canon h) ∧ ∀ a b, S.canon a → (S.canon b → a.rest = b.rest → a = b) ∧ ∀ w ∈ (Call.hdr a).ins, Codec.toLE 32 w.toNat <:+: a.rest
  num : S.o.num = numW ∧ S.o.lt = W4.lt ∧ 0 < S.m ∧ 16 ≤ S.cells
  size : S.c.P.num = id ∧ S.b0.d ≤ 6 ∧ S.m ≤ 10 ^ 4 ∧ S.net.v0 ≤ 2 ^ 13 ∧ 0 < S.fin ∧ S.fin ≤ 100 ∧ 2 ^ 20 ≤ S.L.body ∧ 2 ^ 20 ≤ S.L.ev
/-- the functions by name. An instance gives hb (BLAKE3 on bytes), hh, KG, ask, RX and the table's KEMs as closed terms; none is a call of o or of net.H (by inspection, not proved). -/
structure Setup.Real (nt : UInt64) (hb : Bytes → W4) (hh : String → List W4 → W4) (KG : W4 → W4) (ask : W4 → W4 × W4)
    (RX : Branch W4 → Hist → Fact W4 → Wit W4 → Option (Sigs W4)) : Prop where
  o : S.o = opsQuad nt (S.b0.par.chid nt) (S.b0.par.chid nt) ∨ S.o = opsB nt (S.b0.par.chid nt)
  net : S.net = { id := S.net.id, v0 := S.net.v0 } ∧ S.net.id < 2 ^ 32 ∧ ∃ a m, let c := cfNet S.net a m
    S.c.P = c.P ∧ S.c.word = c.word ∧ S.c.dec = decB S.net.H S.c.branch
  hist : ∃ two cv d m, let F (P : Par) (R : Nat) := if d = 0 then hGap P two R else hQuad P two cv d m R
    (d = 0 ∨ 0 < m) ∧ (∃ R, S.Hs = F S.b0.par R) ∧ ∀ n, ∃ R, (S.ev (row S n)).1 = F (br S n).par R
  live : S.T.live ∧ ∀ n, 2 ^ 20 ≤ S.b0.par.E * (hs S n).cap
  rest : (S.hid = fun h => hb h.rest) ∧ S.hh = hh ∧ S.KG = KG ∧ S.ask = ask ∧ S.RX = RX
@[reducible] def net : Net where
  I := W4; Blk := Blk; Wit := Tb; Hdr := Hdr; Tx := Tx; Form := Form; Key := Key; Ro := Roster W4 × Option Text; Pages := SingleDevice.Screen × List W4
  Pf := Nat × Fact W4 × Wit W4; Ask := Nat × List W4; Call := Call
  gen := S.gen; id b := S.hid b.1; hdr := (·.1); time := (·.1.time); work b := S.work b.1; atom s := 2 ^ 128 ≤ s.toNat
  ok := ok S; row := row S; txs := txsOf S; txid := (·.id); pub := Tx.pub; made := made S; hit := hit S
  one := one S; many := many S; nm i := S.o.num i; avk := (·.au); accts := S.T.cap; fpOf := fpOf S; owns := owns S; cur := cur S
  mine := mine S; mac := mac S; secret := secret S; view := viewW S; read := read S
  tx := Form.tx S; takes := takes S; fee := Form.fee S; full := full S; count := Form.count; shape := Form.shape S; coins := Form.coins; spends := Form.spends S
  holds _ x := rel S x.1 x.2.1 x.2.2 == some []; clash := clash S
  lists := (·.2); size x := [x.1, x.2.length]; shows b w := (bodies S b).any (·.pairs.any fun g => g.1 == w || g.2 == w)
  can k c := can S k c.length; ripe := ripe; fits l t n := l.toNat % 256 == S.b0.alg && 2 ≤ t && n < 256 && n ≤ 2 ^ S.b0.d && S.T.rows.all (t ≤ ·.tmax)
  fixed := S.T.rows.any fun b => b.cc || b.r < b.tmax
  top f := 4 * S.m * (f.tx S).u S; salt f := f.co.zip (f.tb.map (·.1.item S.o))
  fin := S.fin; life := 39; maxIn := 64; gap := 600; pace := 10
end LedgerRules.HushGames.OnceLinks
