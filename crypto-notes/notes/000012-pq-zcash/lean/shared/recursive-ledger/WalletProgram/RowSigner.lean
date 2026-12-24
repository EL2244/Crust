import WalletProgram.WalletTypes
import LedgerRules.AuthorityOrdering
/-! The row signer, pure over Ora.call: X tk, w link proof, G row, R test, i code digest. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits
/-- a round, RAM only: what each signer is sent and the words of its test; a cell's evidence before and after its signed rows -/
structure Rd where (ask : List (List W × List W) := []) (ev : List (ByteArray × Nat × ByteArray) := [])
variable (d : Dial) (r dq : Nat) (a : Ora)
def one (x : Option (List ByteArray)) : Option ByteArray := x.bind (·.head?)
def tkE (se : W) : W := ((one (a.call 'X' [enc se])).bind dec).getD .z
def seOf (s : W) : W := key d.o s 5 3
def ccU (n : Nat) (u v : W) : W := d.o.H 1071 (if n == 0 then [u, v] else [v, u])
def catB (l : List ByteArray) : ByteArray := l.foldl (· ++ ·) .empty
structure CellE where (x : SPub W U) (k : Nat) (coin : Nat → Nat → List W → W) (tk cs : List W) (oin : ByteArray)
def CellE.u (c : CellE) (n : Nat) : W := d.o.H 202 [c.coin 1 n [], c.tk.getD n .z]
/-- link: reads no txid; a one-plan account is a quorum of one -/
def cellsE (k : AK) (p : Plan W) (pl : List Nat) : List CellE := let q := p.q; let cid := ((one (a.call 'i' [])).map b3).getD .z
  let (Q, pl) : Quo W × List Nat := if q.tau.isSome then (⟨1, [(.z, tkE a (seOf d p.tmp))], .z⟩, [0]) else (⟨.ofNat k.t, k.ks, d.o.H DomainTagNumber.hv [k.vr]⟩, pl); let wd := d.sp != 0 && r < pl.length
  let ls := Plan.links d.o d.P ⟨⟨q.hd, [], .z, .z, .z, .z, .z, .z, 0, 0, 0, none⟩, q, Q.au d.o dq, .z, [], ⟨.z, .z, .z, 0, 0, false⟩, true⟩
  ls.zipIdx.map fun ((x, w, _), i) => let c := c0E d x; let pc := (pl.drop (r * i)).take r; let j := (if i == 0 then ls.length else i) - 1; let h := headW d.o dq Q; let zs := p.dr.hd.As
    let w := match wd, ls[j]? with | true, some y => { w with zP := y.2.1.z, restP := y.2.1.rest, blindsP := y.2.1.blinds } | _, _ => w
    let h := if d.sp == 0 then h else { h with ws := h.ws ++ if wd then [zs.getD i .z, zs.getD j .z] else [.z, .z], ns := h.ns ++ if wd then [tight r (sfn pl) i, tight r (sfn pl) j] else [0, 0] }
    let coin (t n : Nat) (y : List W) := d.o.H 32 ([p.tmp, (k.pk d 0).hk, d.o.num t, cid, c, d.o.num (pl.foldl (· * 17 + · + 1) 0 : Nat), d.o.num n] ++ y)
    let tk := (List.range r).map fun n => match pc[n]? with | some m => (Q.ks.getD m default).2 | none => tkE a (coin 2 n [])
    ⟨x, pc.length, coin, tk, tk.zipIdx.scanl (fun c y => stepE c (coin 1 y.2 []) y.1) c,
      vecK (Tr.oin.flat ({ x with m := .z }, w, h :: tk.zipIdx.map fun (e, n) => let m := pc.getD n 0; (⟨[(Q.ks.getD m default).1, e, coin 1 n []], [], [], pathOf d.o DomainTagNumber.kn dq (Q.lv d.o) m⟩ : Rw)))⟩
def ccE (k : AK) (p : Plan W) (pl : List Nat) : List W := (cellsE d r dq a k p pl).map fun c => ccU d 0 (c.u d 0) (c.u d 1)
/-- the words of a row: s, cc and (first row) c_0 are the signer's own, for a cell of its range -/
def rowW (q : SReq W) : List W → Option (List W)
  | [al, c, nu, n, rw, i, uo] => let k := q.lo + i.toNat; let x := q.hd.spub d.o d.P k
    if q.hi ≤ k || 15 < n.toNat || d.sp == 0 && k != q.lo then none else
    some ([al, if n == d.o.num 0 then c0E d x else c, nu, sE d x, rw] ++ if d.he && d.cc q.hd.branch then [d.o.num (n.toNat + 1 : Nat), q.hd.cc.getD k .z, uo] else [])
  | _ => none
/-- the device's test of its own cc -/
def occE (tk : W) (q : SReq W) : List W → Bool
  | [al, _, _, n, _, i, uo] => n.toNat < 2 && q.hd.cc[q.lo + i.toNat]? == some (ccU d n.toNat (d.o.H 202 [al, tk]) uo) | _ => q.tau.isSome
/-- open: B holds the draw; all unused rows are signed at once -/
def openE (k : AK) (p : Plan W) (pl : List Nat) (co : W) : Rd := (((cellsE d r dq a k p pl).zipIdx.mapM (m := Option) fun ((c : CellE), (i : Nat)) => do
    let s := sE d c.x; let B := c.coin 7 0 [co]; let rw := c.coin 5 0 [s, B]; let cr := c.cs.getLastD .z
    let g :: l :: _ ← a.call 'w' [⟨#[1]⟩, c.oin, .empty, enc (c.coin 8 0 [B])] | none
    let rq (n : Nat) := [c.coin 1 n [], c.cs.getD n .z, c.coin 3 n [s, B], d.o.num n, rw, d.o.num i, c.u d (1 - n)]
    let sp ← ((List.range r).drop c.k).mapM fun n => (rowW { d with sp := 1 } p.q (rq n)).bind fun w => one (a.call 'G' [enc (c.coin 2 n []), ofWords w])
    guard (p.tmp != W4.z && g == enc cr)
    pure ((List.range c.k).map fun n => (rq n, if d.he && d.cc p.q.hd.branch then [c.u d n, p.q.hd.cc.getD i .z, s, rw, d.o.num (n + 1 : Nat)] else [c.cs.getD n .z, c.cs.getD (n + 1) .z, s, rw]),
      g ++ l ++ ofWords (c.x.m :: c.cs.take r ++ [rw]), c.k, catB sp)).map fun l => Rd.mk (l.flatMap (·.1)) (l.map (·.2))).getD {}
/-- form: rows in the order of the places -/
def closeE (x : Rd) (gs : List ByteArray) : ByteArray := enc (enc ([] : List Rw), if gs.length != x.ask.length then .empty else
  (x.ev.foldl (fun (o, rs) y => (o ++ y.1 ++ catB (rs.take y.2.1) ++ y.2.2, rs.drop y.2.1)) (ByteArray.empty, gs)).1)
/-- the one-plan key signs after the consent -/
def hotE (k : AK) (p : Plan W) (co : W) : ByteArray := let x := openE d r dq a k p [] co
  closeE x (x.ask.filterMap fun y => (rowW d p.q y.1).bind fun w => one (a.call 'G' [enc (seOf d p.tmp), ofWords w]))
end WalletNet.PlanLaws
