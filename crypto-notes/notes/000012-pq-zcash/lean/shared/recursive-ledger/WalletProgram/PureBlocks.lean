import WalletProgram.WalletTypes
import ByteInstance.LightHost
/-! Blocks, scan, disk keys, own-file advice. Pure. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits
variable (cf : Conf)
def hd (h : Hdr) : W × W × W × Nat := (h.id, h.parent, h.anc, h.nonce.a.toNat * 15 / 2)
def ents (y : Nat) (cb : Bool) (l : List (Nat × Lane.Out Nat)) : List (Lane.Ent Nat) := (l.filter (·.2.kind == 0)).map fun m => ⟨m.1, m.2.v, m.2.d, m.2.w, y, cb⟩
/-- lane entries made, ids spent, free sections, units; l: length below -/
def keep (h : Hdr) (b : Blk W) (lb : ByteArray) (l : Nat) : Bk := let d := cf.d; let hs := (netK d).heads b; let y : LBlk W := ((TransparentLane.cutG lb.toList).1, hs, []); let w := FixedLane.wire lb
  let fm (c n : Nat) (s : Option FixedLane.Sc) : WalletRules.Form := ⟨c, n, (s.map (enc · |>.size)).getD 0, 0, (s.map (·.outs.length)).getD 0⟩
  ⟨h.id, h.anc, b, ((TransparentLane.reads FixedLane.cz).secs y).flatMap fun x => ents x.1.1 x.1.2.1 (TransparentLane.idsX FixedLane.cz x), (TransparentLane.reads FixedLane.cz).ins y,
    hs.zipIdx.map (fun z => let x := (w.bind (·.tied[z.2]?)).join.toList; (z.1.txid, x.flatMap (·.ins.map (·.id)), x.flatMap (·.outs))) ++ (w.toList.flatMap (·.free)).map fun z => ((z.head FixedLane.cz).1, z.ins.map (·.id), z.outs), WalletRules.countAll (((unm b).1.flatten.zipIdx.map fun z => fm z.1.1.As.length ((bodyC (d.sel (d.hi l)).P).enc z.1.1).length (w.bind (·.tied[z.2]?)).join) ++ (w.toList.flatMap (·.free)).map (fm 0 0 <| some ·)), none, [], []⟩
def readF (h : Hdr) (x : ByteArray) (ch : List Bk) : Option Bk := do
  let y : ByteArray × ByteArray ← dec x
  pure (keep cf h (← spv (netK cf.d) ((netK cf.d).stOf (blks ch)) (h, x)).2 y.2 ch.length)
/-- streaming: the same bytes, tested on the header's two words with no state; nothing is read below the birthday -/
def readS (h : Hdr) (x : ByteArray) (ch : List Bk) : Option Bk := let l := ch.length; let P := (cf.d.sel (cf.d.hi l)).P
  if l ≠ h.height then none else if l < cf.birth then some ⟨h.id, h.anc, [], [], [], [], 0, none, [], []⟩ else
  ((dec x).filter fun (y : ByteArray × ByteArray) => (netK cf.d).laneW y.2 == h.laneH && rootOf P cf.d.o y.1.toList == some h.wtx).bind fun y =>
    (((blkC P).parse y.1.toList).filter fun z => z.1.all (·.txs.all (·.branch == P.branch)) && (FixedLane.wire y.2).all (·.y == 1 + l)).map fun z => keep cf h (addM cf.d.o ((HeaderBytes.unw z.1).map (·.1)) z.2 y.2) y.2 l
def got (a : AK) (b : Body W) : List (ChainCircuits.Got W) := let d := cf.d; let T := cf.tb.tab
  if b.n == 0 then (T.m.minted d.o d.P a.au a.vr (mintRow b)).toList else ((DefaultFormat.all T).flatMap (·.scan d.o (d.sel (d.nb b.branch)).P a.au a.vr b)).eraseDups
def rd (a : AK) (b : Body W) : List (Nat × Note W) := (got cf a b).map fun y => (y.j, y.nt)
def ownC (v : TransparentLane.View) (e : Lane.Ent Nat) : Bool := !v.keys.isEmpty && v.own FixedLane.prim ⟨0, e.v, e.d, e.w⟩
/-- notes of value 0 are never held -/
def notes (ks : Ks) (b : Blk W) : List Nt := ks.zipIdx.flatMap fun a => ((scanK cf.d.o cf.d.P (some <| a.1.pk cf.d ·) (rd cf a.1) b).filter (·.2.v != 0)).map fun y => .note a.2 y.1 y.2
def coins (ks : Ks) (l : List (Lane.Ent Nat)) : List Nt := if l.isEmpty then [] else ks.zipIdx.flatMap fun a => let v := a.1.lane cf.d; (l.filter (ownC v)).map (.coin a.2)
def scan (ks : Ks) (b : Bk) : List Nt := match b.found with | some l => l | none => notes cf ks b.blk ++ coins cf ks b.made
def hitN (ks : Ks) (b : Blk W) : Nt → Bool | .note a j x => (ks[a]?).any fun k => hitK cf.d.o cf.d.P cf.d.hs (k.pk cf.d j) b x | _ => false
def hit (ks : Ks) (b : Bk) : Nt → Bool | .coin _ e => b.spent.contains e.id | x => hitN cf ks b.blk x
def txids (b : Bk) : List W := b.txs.map (·.1) ++ b.own
/-- the words of notes xs at the indices that the block shows -/
def words (ks : Ks) (xs : List Nt) (b : Blk W) : List W := let es := (b.flatten.map (·.1.x)).eraseDups
  xs.flatMap fun | .note a j x => (ks[a]?).toList.flatMap fun k => let mk := (k.pk cf.d j).mkk cf.d.o cf.d.P x; es.map (cf.d.hs.Nf (val cf.d.o) mk) | _ => []
def lnW (q : Lane.Out Nat) : W := .ofNat (TransparentLane.hN FixedLane.prim Lane.tOut [q.kind, 0, q.d, q.w])
def Bk.pairs (b : Bk) := let l := (b.blk.flatten.map (·.1)).filter (·.n != 0); (l.map some ++ b.txs.map fun _ => none).zip b.txs
def sentL (a : AK) (y : Option (Body W)) (os : List (Lane.Out Nat)) : List (W × Nat × List W) := let d := cf.d
  let l := y.toList.flatMap fun t => (((DefaultFormat.all cf.tb.tab).flatMap (·.s.sent d.o (d.sel (d.nb t.branch)).P a.vr t)).eraseDups.filter (·.j < 2 ^ 127)).map fun g => (g.fp, g.nt.v.toNat, g.text)
  (l ++ (os.filter fun q => !(!a.zk.isEmpty && (a.lane d).own FixedLane.prim q)).map fun q => (lnW q, q.v, [])).filter (·.2.1 != 0)
def gotL (y : Body W) (g : ChainCircuits.Got W) : Ln := ⟨false, g.nt.cm cf.d.o, [(if y.n != 0 then g.fp else let m := mintRow y; lnW ⟨m.1 / 2 ^ 96, 0, m.1 % 2 ^ 96, m.2.2.1.toNat⟩, g.nt.v.toNat, if g.j < 2 ^ 127 then g.text else [])]⟩
/-- texts received; what the txs ys sent, as the account of their first own input reads it -/
def lines (ks : Ks) (xs : List Nt) (b : Pack W) (ys : List (Option (Body W) × W × List Nat × List (Lane.Out Nat))) : List Ln :=
  ks.flatMap (fun a => b.flatMap fun y => ((got cf a y.1).filter (·.nt.v != 0)).map (gotL cf y.1)) ++ ys.filterMap fun y =>
    ((xs.find? fun | .coin _ e => y.2.2.1.contains e.id | x => y.1.any fun t => hitN cf ks [[(t, 0, .z)]] x).bind (ks[·.acct]?)).map fun a => ⟨true, y.2.1, sentL cf a y.1 y.2.2.2⟩
/-- kept: notes and coins found, bodies that spend (no memo), own ids spent, txids and lane outputs of what spends, history -/
def thin (ks : Ks) (xs : List Nt) (b : Bk) : Bk := let f := scan cf ks b; let xs := xs ++ f; let cs := xs.filterMap fun | .coin _ e => some e.id | _ => none
  let ws := Std.HashSet.ofList (words cf ks xs b.blk); let ys := b.blk.flatten.filter fun y => y.1.pairs.any (ws.contains ·.1); let ts := (ys.filter fun y => xs.any (hitN cf ks [[y]])).map (·.1.m cf.d.o cf.d.P)
  let own (t : W × List Nat × List (Lane.Out Nat)) := ts.contains t.1 || t.2.1.any cs.contains
  { b with blk := [ys.map fun y => ({ y.1 with memo := [] }, y.2)], made := [], spent := b.spent.filter cs.contains, txs := b.txs.filter own
           found := f, own := (b.blk.flatten.filter fun y => y.1.n != 0 && ownHd cf ks y.1.toHd).map (·.1.m cf.d.o cf.d.P), log := lines cf ks xs b.blk.flatten (b.pairs.filter (own ·.2)) }
/-- for the screen: a function of the View -/
def history (ks : Ks) (box : List Nt) (ch : List Bk) := ch.map fun b => let t := if b.found.isSome then b else thin cf ks box b; (t.log, t.txs)
def known (l : Nat) : Bool := cf.till == 0 || l < cf.till
def nB (n : Nat) : Bytes := if n < 128 then [.ofNat n] else .ofNat (n % 128 + 128) :: nB (n / 128)
def AK.nums (a : AK) : List Nat := a.au.toNat :: a.vr.toNat :: a.t :: a.ks.length :: a.zk.length :: (a.ks.map (·.1.toNat) ++ (a.ks.map (·.2.toNat) ++ a.zk))
def keyB (ks : Ks) : Bytes := (ks.flatMap (·.nums)).flatMap nB
def diskKey (ks : Ks) : W := hh "disk" (ChainCircuits.toWords (keyB ks))
def tag (stream : Bool) (ks : Ks) : W := hh "tag" [diskKey ks, b3 (enc (stream, cf.birth, (netK cf.d).reader))]
def saltOf (ks : Ks) (co : W) : W := hh "salt" (co :: ks.map fun a => key cf.d.o a.vr 6 0)
def mac (ks : Ks) (b : ByteArray) : ByteArray := enc (hh "mac" [diskKey ks, b3 b])
def sealB (ks : Ks) (b : ByteArray) : ByteArray := mac ks b ++ b
def openB (ks : Ks) (x : ByteArray) : Option ByteArray := let y := x.extract 32 x.size; if x.extract 0 32 = mac ks y then some y else none
/-- own files: a held note is parked if its advice fails at the tip -/
def parked (a : Ora) (ks : Ks) (ch : List Bk) : Nt → Nat → Bool
  | .note i j m, _ => let n := ch.length; let d := cf.d.sel (cf.d.hi n); (do
      let key := (← ks[i]?).pk d j; let q ← a.find n (m.cm d.o); let (c, fr, hr) ← a.front n; guard (c == n)
      let hs ← d.H.view hr (((ch.take (3 * d.P.E)).flatMap (·.blk.flatten)).flatMap fun y => y.1.pairs.flatMap fun g => [g.1, g.2])
      acceptL d.o d.P d.hs ⟨n, fr, [], [], hs, []⟩ key m q <$> d.H.asm (d.P.x n) [] a.row (psOne d.o d.P (key.mkk d.o d.P m) (birth d.o d.P q))) != some true
  | _, _ => false
/-- after a block: low paths of new notes, with values; at an epoch's end, rows. To the local port only -/
def cutter (ks : Ks) (ch : List Bk) (box : List (Nt × Nat × Nat)) : List (String × ByteArray) := let d := cf.d; let l := ch.length; let w := (l - 1) / d.P.E
  let ns := box.filterMap fun | (.note a j x, y) => (ks[a]?).map fun k => (x.cm d.o, k.pk d j, x, y) | _ => none
  ("", (ByteArray.empty.push 24) ++ enc ((ns.filter (·.2.2.2.1 == l)).map fun y => (y.1, W4.ofNat y.2.2.1.v.toNat)).unzip) :: if l % d.P.E != 0 then [] else ch.head?.toList.map fun b => ("", (ByteArray.empty.push 23) ++
    enc (w, b.id, ((ns.filter (·.2.2.2.2 == 0)).mergeSort (·.2.2.1.v ≥ ·.2.2.1.v)).flatMap (fun y => [y.1, d.hs.Nf (val d.o) (y.2.1.mkk d.o d.P y.2.2.1) (.ofNat w)]), (ns.filter fun y => y.2.2.2.2 == 0 || y.2.2.2.2 > (w - 1) * d.P.E).map (·.1)))
end WalletNet.PlanLaws
