import WalletProgram.RowSigner
import ByteInstance.SectionFee
import LedgerRules.SingleDevice
/-! Devices: what the host sends and tests, the device itself, the user's test. Pure but for Ora.ver and Sd's two closures. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits
instance : Cod (Card W) := ⟨fun c => Cod.put (c.single, c.label, c.t, c.n, c.place, c.root, c.vr, c.key, c.lz), fun b i => (Cod.get b i).map fun (x : (Bool × W × U × Nat × Nat × W × W × W × W) × Nat) =>
  let (a, l, t, n, p, r, v, k, z) := x.1; (⟨a, l, t, n, p, r, v, k, z⟩, x.2)⟩
deriving instance DecidableEq for Card, AK
structure Pt where (a b : W) (z : Nat)                       -- leaf and lane key, or a share
structure Ro where (ks : List (W × W)) (cs : List W) (zk ord : List Nat)      -- by place; ord: the link of each place at enrolment
structure Cd where (c : Card W) (en : W) (k : AK)
structure Rq where (c : Card W) (en : W) (zk : List Nat) (q : Option (SReq W)) (ev : List W) (sec : Option FixedLane.Sc) (y : Nat) (x : List W)      -- x: a round's words
structure Sh where (kind : Nat) (br : U) (j : Nat)      -- as in addr's choice: 0 pool (fresh or default), 2 mint, 3 lane
cod Pt
cod Ro
cod Cd
cod Rq
cod Sh
/-- the branch table of a dial; r = 0 (ideal runs): 3 -/
def tabOf (d : Dial) (r dq : Nat) (nc : Bool → Nat × Nat := fun _ => (2, 1024)) : Table W := let r := if r == 0 then 3 else r; let T := d.st.getD ⟨[], psN 8 2, 8⟩
  ⟨(if d.up.isSome then [false, true] else [false]).map fun b => let P : Par := { (d.sel b).P with off := fun _ => false }
    ⟨P, if d.eo then .e else if d.sp != 0 then .spread else .sc, r, if d.sp != 0 then 16 else r, d.cc P.branch, false, DefaultFormat.row T P.branch, .ofNat P.branch.toNat, 1, dq, (nc b).1, (nc b).2, fun _ => rfl⟩, T.m, T.cap⟩
/-- a roster's label ends in the leaf's alg -/
def labelOf (w : W) : W := { w with a := w.a >>> 8 <<< 8 + 1 }
variable (cf : Conf)
def ltx (t : Nat) (zk : List Nat) : TransparentLane.Text := ⟨1, t, 0, 0, zk⟩
def Ro.tx (y : Ro) : TransparentLane.Text := ltx (cf.t % 2 ^ 64) y.zk
def Ro.r (y : Ro) : Roster W := ⟨cf.label, if y.zk.isEmpty then .z else (y.tx cf).lz FixedLane.prim, .ofNat cf.t, y.ks, y.cs⟩
/-! The host. Lane texts up to t = 3 (relay). -/
def ros1 (l : List Pt) : Option Ro := let s := l.zipIdx.mergeSort fun a b => !cf.d.o.lt b.1.a a.1.a
  some ⟨s.map fun x => (x.1.a, x.1.b), [], if cf.t ≤ 3 then s.map (·.1.z) else [], s.map (·.2)⟩
def ros2 (y : Ro) (l : List Pt) : Ro := { y with cs := y.ord.map fun i => (l[i]?.map (·.a)).getD .z }
def Ro.card (y : Ro) (p : Nat) (k : W) : Card W := let R := y.r cf; ⟨false, R.label, R.t, R.ks.length, p, root cf.d.o DomainTagNumber.kn cf.dq ((R.quo cf.d.o).lv cf.d.o), R.vr cf.d.o, k, R.lz⟩
def Ro.lk (y : Ro) : List Nat := if (y.r cf).lz = .z then [] else y.zk      -- no text, no lane
def Ro.ak (y : Ro) : AK := ⟨(y.card cf 0 .z).avk cf.d.o cf.dq .z, (y.r cf).vr cf.d.o, cf.t % 2 ^ 64, y.ks, y.lk cf⟩
def keysR (y : Ro) : Ks := [y.ak cf]
def fit (y : Ro) (x : Cd) : Bool := y.ks[x.c.place]?.any fun k => x.c = y.card cf x.c.place k.1 ∧ x.k = y.ak cf ∧ y.ks.length = cf.n ∧ cf.t < 2 ^ 64
def cdAcct (x : Cd) : Nat := if x.c.single then x.c.label.toNat else 0
def apart (k : Ks) : Bool := decide (k.Pairwise fun a b => a.au ≠ b.au ∧ W4.ofNat (a.lane cf.d).rho ≠ .ofNat (b.lane cf.d).rho)
def keys1 (l : List Cd) : Option Ks := ((List.range cf.tb.cap).mapM fun (i : Nat) => (l.find? fun x => x.c.single && x.c.label == cf.d.o.num i).map (·.k)).filter (apart cf)
def place (x : Cd) : Nat := x.c.place
def need (ks : Ks) (p : Pl) : Nat := max 1 ((ks[p.act.acct]?.map (·.t)).getD 1)
def rosName (y : Ro) : W := (y.ak cf).au
def getCopy (b : ByteArray) : Option (W × Nat × Ro) := (dec (b.extract 32 b.size)).filter fun _ => b.extract 0 32 == enc (b3 (b.extract 32 b.size))
/-- label, t and n come from the copy -/
def Conf.copy (b : ByteArray) : Conf := ((getCopy b).map fun y => { cf with label := y.1, t := y.2.1, n := y.2.2.ks.length }).getD cf
/-- the copy that she names, if its avk is her name. none: mute; some none: no name, no copy -/
def pickNamed (nm : Option W) (cp : Option ByteArray) : Option (Option Ro) := match nm, cp with
  | none, none => some none
  | some n, some b => (((getCopy b).map (·.2.2)).filter fun y => 1 < cf.n && (rosName cf y == n && y.ks.length == cf.n)).map some
  | _, _ => none
def putRoster (y : Ro) : ByteArray := let b := enc (cf.label, cf.t, y); enc (b3 b) ++ b
def Rd.at (rd : Rd) (p : Pl) (x : Cd) := rd.ask[(p.quo.getD []).idxOf x.c.place]?
def rows : Nat := (cf.tb.rows.head?.map (·.r)).getD 0
def rounds (p : Pl) : Bool := cf.d.eo && p.plan.any (·.q.tau.isNone)
def round (a : Ora) (ks : Ks) (p : Pl) (co : W) : Rd := match rounds cf p, ks[p.act.acct]?, p.plan with
  | true, some k, some y => openE (cf.d.sel (cf.d.nb y.q.hd.branch)) (rows cf) cf.dq a k y (p.quo.getD []) co | _, _, _ => {}
/-- the signer's test: the hash signature under the leaf's key, or the row signer's row on the round's words -/
def ver (a : Ora) (w : Option (List W × List W)) (k m : W) (g : ByteArray) : Bool := if cf.d.eo then w.any fun w => (a.call 'R' [ofWords w.2, g]).isSome else a.ver k m g
def req (_ : Ora) (_ : Ks) (p : Pl) (rd : Rd) (x : Cd) : Rq := ⟨x.c, x.en, x.k.zk, p.plan.map (·.q), p.ev, p.sec, p.y, ((rd.at p x).map (·.1)).getD []⟩
/-- every input signs under leaf 0: the program's texts have one leaf -/
def secLeaves (x : FixedLane.Sc) : List Nat := (x.ins.map fun _ => 0).eraseDups
def parOf (b : U) : Par := (cf.d.sel (cf.d.nb b)).P
def txOf (q : Option (SReq W)) (x : Option FixedLane.Sc) : W := match q with | some q => q.hd.m cf.d.o (parOf cf q.hd.branch) | none => (x.map (·.head FixedLane.cz |>.1)).getD .z
def lamOf (n : TransparentLane.Prim) (v : TransparentLane.View) (i : Nat) : Nat := ((v.leaves[i]?).map (TransparentLane.lw n)).getD 0
/-- one member's answer, alone: the txid, the signature under the key of its place, each lane signature that the section needs of it -/
def good (a : Ora) (ks : Ks) (p : Pl) (rd : Rd) (x : Cd) (g : Sg) : Bool := ks[p.act.acct]?.any fun k => let q := p.plan.map (·.q); let tx := txOf cf q p.sec
  let ms := (q.filter (·.tau.isNone)).toList.map fun q => q.msg cf.d.o (parOf cf q.hd.branch); let pk := k.zk.getD x.c.place 0
  let lams := (p.sec.toList.flatMap secLeaves).map (lamOf FixedLane.prim (k.lane cf.d))
  (p.quo.all (·.contains x.c.place) && !(ms.isEmpty && lams.isEmpty) && (p.sec.toList.flatMap secLeaves).all (fun _ => x.c.place < k.zk.length) && q.all fun q => (ChainCircuits.sign cf.d.o (parOf cf q.hd.branch) byWord (fun _ _ => true) k.au q).isSome) && g.tx == tx && g.ss == ms.map (k.au, ·) && (!ms.isEmpty || g.g.isEmpty) && ms.all (fun m => k.ks[x.c.place]?.any (ver cf a (rd.at p x) ·.1 m g.g)) && g.ls.map (·.1) == lams.map (pk, ·) &&
  g.ls.all fun s => (p.sec.bind fun z => TransparentLane.laneMsg FixedLane.cz p.y z tx ((q.map (toInt ·.hd.vbal)).getD 0) s.1.2).any fun m => FixedLane.prim.verify (Codec.toLE 32 pk) (TransparentLane.lctx FixedLane.prim) (Codec.toLE 32 m) s.2.data.toList && a.lok (.ofNat pk, .ofNat m)
/-- choice = account + 16 kind (0 fresh, 1 default, 2 mint, 3 lane) + 64 version -/
def addr (ks : Ks) (l : Nat) (tip : W) (c : Nat) (z : W) : Option (Nat × Sh) := ks[c % 16]?.map fun k => let o := cf.d.o; let br := (cf.d.sel (cf.d.hi l)).P.branch
  let V := prefV cf.tb.tab br (c / 64 % 4); let ik := V.s.key o k.vr 0 0
  (c % 16, match c / 16 % 4 with
    | 0 => ⟨0, br, DefaultFormat.issue o V ik z tip⟩ | 1 => ⟨0, br, V.s.issue o ik .z⟩ | 2 => ⟨2, br, DefaultFormat.mintD o cf.tb.tab k.vr z tip⟩
    | _ => ⟨3, br, (hh "lane-j" [key o k.vr 7 0, z, tip]).toNat % 2 ^ 96⟩)
def putV (h : Sh) (f : Par → Vs W → Adr W) : List W := ((cf.tb.at? h.br).bind fun b => (DefaultFormat.ver b.par cf.tb.tab h.j).map fun V => V.1.s.putA cf.d.o (f b.par V.1)).getD []
/-- the string that an honest device of the account shows: the host prints it, the user compares -/
def strOf (k : AK) (h : Sh) : List W := match h.kind with
  | 0 => putV cf h fun P => adrV cf.d.o P k.au k.vr h.j
  | 2 => (cf.tb.at? h.br).toList.flatMap fun b => let n := (cf.tb.m.mint cf.d.o b.par k.au k.vr (h.j, 0, .z, 0)).nt; [h.j / 2 ^ 96, h.j % 2 ^ 96, (kOf (val cf.d.o) n.rcm n.pk).toNat].map .ofNat
  | _ => [0, h.j, ((k.lane cf.d).addr FixedLane.prim h.j 1).w].map .ofNat
/-! The device: a seed; leaf and signature by the signer's code. -/
structure Sd where (sn : Nat) (kl : W → W × W) (sign : W → W → List W → W → ByteArray)      -- account seed, message, row words, coin
abbrev Sd.w (s : Sd) : W := TransparentLane.acctSeed FixedLane.prim s.sn
def br0 : U := (cf.tb.rows.head?.map (·.par.branch)).getD 0
abbrev Scn := SingleDevice.Screen × List W      -- the screen; an address as words
variable (s : Sd)
def occ (x : List W) (sd : W) (c : Card W) (q : SReq W) : Bool := !cf.d.cc q.hd.branch || occE cf.d (s.kl (c.seed cf.d.o sd)).2 q x
def dev (br : U) (a : SingleDevice.Ask) (x : List W := []) := (SingleDevice.device FixedLane.prim cf.d.o cf.tb (fun _ => s.kl) FixedLane.cz (occ cf s x) s.sn br a).filter (·.1.fit)
def mkCd (ks : List (W × W)) (zk : List Nat) : SingleDevice.Screen × SingleDevice.Ans → Option (Scn × Cd)
  | (g, .card y) => match dev cf s (br0 cf) (.view y.1 y.2) with | some (_, .words (a :: v :: r)) => some ((g, []), ⟨y.1, y.2, a, v, y.1.t.toNat, ks ++ (r.take 1).map (y.1.key, ·), zk ++ r.tail.map (·.toNat)⟩) | _ => none
  | _ => none
def mkPt : SingleDevice.Screen × SingleDevice.Ans → Option (Scn × Pt) | (g, .words l) => some ((g, []), ⟨l.getD 0 .z, l.getD 1 .z, (l.getD 2 .z).toNat⟩) | _ => none
def dOne (i : Nat) := (dev cf s (br0 cf) (.one i)).bind (mkCd cf s [] [])
def dLeaf := (dev cf s (br0 cf) (.leaf cf.label (ltx cf.t (.replicate cf.n 0)).less)).bind mkPt
def dShare (y : Ro) := (dev cf s (br0 cf) (.share (y.r cf))).bind mkPt
def dEnrol (y : Ro) := (dev cf s (br0 cf) (.join (y.r cf) (y.tx cf))).bind (mkCd cf s y.ks (y.lk cf))
def dShw (x : Cd) (h : Sh) : Option Scn := (dev cf s h.br (match h.kind with | 0 => .shw x.c x.en h.j | 2 => .shwM x.c x.en h.j | _ => .shwL x.c x.en (ltx x.c.t.toNat x.k.zk) h.j)).map fun
  | (g, .adr a) => (g, putV cf h fun _ _ => a) | (g, _) => (g, (if g.kind == 4 then 0 :: g.told.drop 2 else g.told).map .ofNat)
def Rq.row (x : Rq) : List W := (x.q.bind fun q => rowW (cf.d.sel (cf.d.nb q.hd.branch)) q x.x).getD []
/-- units of a section once signed (secF) -/
def unL (x : FixedLane.Sc) : Nat := Relay.units 0 0 (TransparentLane.secC.enc { x with ins := x.ins.map fun i => { i with tris := i.tris.map ({ · with ev := .replicate 17088 0 }) } }).length x.outs.length
/-- the request as the device reads it -/
def Rq.ask (x : Rq) (co : W) : Option (U × SingleDevice.Ask) := let l := x.sec.map fun z => (⟨x.y, z, [], ltx x.c.t.toNat x.zk, secLeaves z, (enc co).toList.take 16⟩ : SingleDevice.Lq); let br : U := .ofNat (FixedLane.cz.branch x.y)
  match x.q with
  | some q => (((DefaultFormat.row cf.tb.tab br).find? fun V => q.hd.memo.head? == some (V.1.s.par cf.d.o) && (!cf.d.eo || q.tau.isSome || !(x.row cf).isEmpty)).bind (getYV cf.d.o x.ev ·.1)).map fun ys => (br, .press x.c x.en ys q l)
  | none => (l.filter fun l => cf.m * unL l.x ≤ secFee l.x && secFee l.x ≤ 4 * (cf.m * unL l.x)).map fun l => (br, .lane x.c x.en l)
def sgOf (x : Rq) (co : W) (ps : List (W × W)) (ls : List ((Nat × Nat) × Bytes)) : Sg :=
  ⟨txOf cf x.q x.sec, ps.map (x.c.avk cf.d.o cf.dq s.w, ·.2), (ps.head?.map (s.sign (x.c.seed cf.d.o s.w) ·.2 (x.row cf) co)).getD .empty, ls.map fun y => (y.1, FixedLane.ba y.2)⟩
def dPress (x : Rq) (co : W) : Option (Scn × Sg) := ((x.ask cf co).bind fun a => dev cf s a.1 a.2 x.x).bind fun | (g, .sigs ps ls) => some ((g, []), sgOf cf s x co ps ls) | _ => none
/-! The user. Fingerprints are those that payees' screens show for the strings. Which coins a deposit or a lane payment spends is the host's pick (vin is read off the screen): all comes back as kept, own, meant or fee. -/
/-- she knows her account by index, or by the name (avk, which binds the lane text) on her roster copy -/
def who (i : Nat) (nm : W) : SingleDevice.Who := if cf.n == 1 then .idx i else .avk nm
def Act.one (a : Act) (g : SingleDevice.Screen) : Option SingleDevice.Act := let src := a.src; let sh := a.kind == .deposit; let fr := a.kind == .lane; let was := if a.was = .z then none else some a.was
  let L : SingleDevice.LMeans := ⟨if fr && a.amt != 0 then a.amt else if sh || fr then (g.lane.map (·.1.vin)).getD 0 else 0, a.late + 1, a.outs.drop a.self, if fr then a.cap else 0, [], if g.lane.any (·.1.leaf.isEmpty) then [] else [(if cf.n == 1 then 1 else cf.t, 0)]⟩
  if fr then (if a.to.isEmpty && (a.amt != 0 || !a.outs.isEmpty) then some (.move src L was) else none) else do
  let br ← g.pages.findSome? fun | .inf .range _ l => l[1]? | _ => none
  let P := parOf cf (.ofNat br.toNat)
  let pay ← a.to.mapM fun y => (DefaultFormat.getPub cf.d.o P cf.tb.tab y.1).map fun (V, x) => (V.s.fp cf.d.o x, (.ofNat y.2.1 : U), y.2.2 ++ .replicate (V.s.t - y.2.2.length) .z)
  guard (a.to.all (·.2.1 < 2 ^ 63))
  pure (.pay { src, pay, keys := if sh then laneKeys (if cf.n == 1 then some a.acct else none) true else [], into := if sh then some src else none
               cells := (max (Vs.cells P (if sh then 0 else a.most) (a.to.length + a.own.length)) (if cf.n == 1 then 0 else cf.t) : Nat)
               cap := a.cap, out := if sh then -a.amt else Lane.vO a.outs, tip := 0, till := if a.last = 0 then a.late else 0, total := if sh || a.amt = 0 then none else some a.amt, last := (a.last : Int) - 1, lane := .z } (if sh || !a.outs.isEmpty then L else none) was)
/-- SingleDevice.give's test, and she counts the notes that come back -/
def means (a : Act) (g : Scn) : Bool := (g.1.head != [] && g.1.pages.countP (· matches .pg (.own ..)) ≤ a.own.length + 2) && ((a.one cf g.1).bind fun x => (who cf a.acct a.src).act cf.d.o g.1 x).any (SingleDevice.yes g.1)
end WalletNet.PlanLaws
