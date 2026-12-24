import WalletProgram.PureBlocks
import WalletProgram.Plans
import WalletProgram.Devices
import WalletProgram.WalletProgram
/-! The program's two instances (archive, stream), the device, the disk. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits
variable (cf : Conf)
@[reducible] def env (st : Bool) : ConsentProgram.Env where
  I := W; B := Bk; K := Ks; N := Nt; P := Pl; A := Ora; F := Fm cf.d; Act := Act
  G := Sg; Wi := Wi; Hx := Hdr; Raw := ByteArray; Ro := Ro; Cd := Cd; Pt := Pt; Rq := Rq; Sh := Sh; J := LaneIn; X := Unit; Rd := Rd
  gen := initId; hash := hh; num w := w.a.toNat; saltOf := saltOf cf
  tag := tag cf st; scan := scan cf; nid := Nt.id cf.d; hit := hit cf; txids := txids
  ins := Pl.ins cf; txid := Pl.txid cf; till := Pl.till; lives := Pl.lives cf; may := Pl.may cf
  hd := hd; work := (·.work); read := if st then readS cf else readF cf; units := (cf.scale * ·.units); known := known cf; stream := st; thin := thin cf
  ok := Act.ok cf; fits := Act.fits cf; count := (·.most); aid := (·.aid); src := (·.acct); again := (·.again); deleg := Act.dg cf; lend := lend cf; eqv := Pl.eqv; kin := Pl.kin cf; key := Act.key cf
  ready _ _ _ _ _ := true; parked := if st then parked cf else fun _ _ _ _ _ => false
  build := build cf (ccE · (rows cf) cf.dq); redo := Pl.redo cf; same := Pl.same cf; prove := prove cf (if st then hyS else hyF); anc := (·.anc); is := isF; job _ f _ _ := jobF f
  fee0 _ _ _ p _ := p.fee0 cf; retry := Pl.retry cf; aim := Pl.aim cf; leave := Pl.leave cf
  due := WalletRules.due; via := WalletRules.via cf.nodes; fin := cf.fin; wait := 4; slack := 7500; gap := 600000
  n := cf.n; me := cf.me; accts := cf.tb.cap; ros1 := ros1 cf; ros2 := ros2; t _ := cf.t; fit := fit cf; keysR := keysR cf; keys1 := keys1 cf
  place := place; acct := (·.act.acct); cdAcct x := if cf.n == 1 && !x.c.single then 999 else cdAcct x; need := need; quorum := (·.quo); rounds := rounds cf; round := round cf
  req := req; good := good cf; addr := addr cf
  x0 := (); side _ k _ _ ch box m _ := ((), if st && m.isNone then cutter cf k ch box else [])
def devK (st : Bool) : ConsentProgram.Dev (env cf st) where
  Sd := Sd; Pg := Scn; one := dOne cf; leaf := dLeaf cf; share := dShare cf; enrol := dEnrol cf; shw := dShw cf; press := dPress cf; means := means cf
set_option synthInstance.maxSize 4096
deriving instance DecidableEq for WPack, Nt, Ln, Bk, Sg, LedgerRules.ConsentProgram.File
abbrev Dk := (W × Array W × Array W × List Bk × List (Nt × Nat × Nat) × List (W × Nat) × List (Nat × Nat) × Array Nat) × List (LedgerRules.ConsentProgram.File W Pl Sg Wi) × Nat
instance : DecidableEq Dk := instDecidableEqProd
/-- bytes that do not read back are not sealed, so no law of the codec is needed -/
def diskEnc {st} (x : Ks × ConsentProgram.Disk (env cf st)) : ByteArray := let v := x.2.1
  let y : Dk := ((v.tag, v.ids, v.ancs, v.chain, v.box.map fun e => (e.x, e.born, e.dead), v.mined, v.coins, v.times), x.2.2); let b := enc y; if dec b = some y then sealB x.1 b else .empty
def load {st} (b : ByteArray) (k : Ks) : Option (ConsentProgram.Disk (env cf st)) := ((openB k b).bind dec).map fun (x : Dk) => let (t, i, a, c, y, m, o, u) := x.1
  (⟨t, i, a, c, y.map fun e => ⟨e.1, e.2.1, e.2.2⟩, m, o, u⟩, x.2)
/-- the configuration read from the dials; birth in epochs -/
def confOf (d : Dial) (as : List String) (p : Nat) : Conf := let b := kn as "birth" * d.P.E; let T := tabOf d (kn as "r") (kn as "dq" 4) fun b => let a := if b then rowKeys as else as; (kn a "strs" 2, kn a "ccap" 1024)
  { d, tb := { T with rows := T.rows.zipIdx.map fun y => let y := ({ y.1 with pin := ((kv (if y.2 == 0 then as else rowKeys as) "pin").map unhx).getD y.1.pin }, y.2); if d.sp == 0 then (if !d.eo && kv (if y.2 == 0 then as else rowKeys as) "prof" == some "R" then { y.1 with au := .recSig } else y.1) else { y.1 with tmax := kn (if y.2 == 0 then as else rowKeys as) "tmax" 16 } }, dq := kn as "dq" 4, n := if p == kn as "shared" 99 then kn as "sn" 3 else 1, label := labelOf (hh "label" [.ofNat p]), t := kn as "sq" 2
    m := kn as "feem" 1, fin := kn as "fin" 24, nodes := 3, till := kn as "eos", birth := b, me := kn as "me", scale := 500 / kn as "pblk" 500
    life := match (parts ((kv as "lg").getD "")).mapM num? with | some [a, b, c] => ⟨a, b, c⟩ | _ => { g := 0 } }
end WalletNet.PlanLaws
