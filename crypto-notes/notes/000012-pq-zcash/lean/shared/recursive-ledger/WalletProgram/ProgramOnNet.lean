import WalletProgram.Instances
import WalletProgram.GameLaws
import WalletGames.RecursiveNet
import ByteInstance.SignatureBytes
/-! The wallet program (env cf st), on the games' net of the recursive design. Ideal prover; an engine whose files are the blocks, with any advice laid over. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames
/-- signer, header chain, first row, the relation of the authority fact -/
structure Xt where
  (KG : W → W) (ask : W → W × W) (sign : W → W → List W → W → ByteArray) (legal : List OnceLinks.Hdr → OnceLinks.Hdr → Bool) (b0 : Branch W)
  RX : Branch W → Hist → Fact W → Wit W → Option (HushGames.Sigs W)
variable (cf : Conf) (X : Xt) (st : Bool)
def hxK (h : Hdr) : OnceLinks.Hdr := ⟨h.parent, h.anc, h.wtx, h.laneH, h.height, (hd h).2.2.2, (enc h).data.toList⟩
def unhxK (h : OnceLinks.Hdr) : Hdr := (dec ⟨h.rest.toArray⟩).getD default
@[reducible] def setup : OnceLinks.Setup := ⟨FixedLane.prim, cf.d.o, cf.tb, X.b0, cf.d.up.toList.map (·.1), cf.d.hs, fun r => ((cf.d.sel (r != 0)).hs, (netK cf.d).fitsH), cf.d.lim, FixedLane.cz, X.KG, X.ask, X.RX,
  initId, fun h => b3 ⟨h.rest.toArray⟩, fun c h => hxK (unhxK h) == h && X.legal c h, fun _ => 0, cf.m, cf.fin, 22, hh, fun h => hxK (unhxK h) == h⟩
abbrev netW := OnceLinks.net (setup cf X)
def Conf.for (g : Option (W × Nat × Nat)) (born : Nat) : Conf := { cf with n := (g.map (·.2.2)).getD 1, label := (g.map (·.1)).getD cf.label, t := (g.map (·.2.1)).getD 1, birth := born }
def AK.key (a : AK) : OnceLinks.Key := ⟨a.au, a.vr, a.t, if a.zk.isEmpty then none else ltx a.t a.zk⟩
def rawOf (b : OnceLinks.Blk) : ByteArray := enc ((⟨b.2.1.toArray⟩, ⟨b.2.2.toArray⟩) : ByteArray × ByteArray)
def actK (k : Ks) (i : Nat) (x : Pay W) (ln lg v : Bool) : Option Act := do
  let a ← k.findIdx? (·.au == x.src); let to ← x.to.mapM fun t => (x.strs.find? (OnceLinks.fpOf (setup cf X) · == t.1)).map (·, t.2); let (lo, po) := to.partition (·.1.length == 3)
  let outs ← lo.mapM fun y => ((OnceLinks.outOf y.1).filter fun _ => y.2.2.isEmpty).map ({ · with v := y.2.1 }); guard (po.all (fun t => ((OnceLinks.adrOf (setup cf X) t.1).map (·.1.s.t)).getD 0 ≤ t.2.2.length) && x.total.elim (!x.to.isEmpty || x.out != 0) (fun t => t != 0 && 0 ≤ x.out) && if ln then x.out ≤ 0 else x.out == Lane.vO outs)
  pure { acct := a, kind := if ln then (if x.out = 0 then .lane else .deposit) else if lo.isEmpty then .pay else .withdraw, to := po, outs, own := [], life := if lg && cf.d.P.win != 0 then 0 else 40, cap := x.cap, fee := 0, only := []
         again := false, deleg := v, oldest := false, most := 64, amt := x.total.getD (-x.out).toNat, aid := .ofNat (min i (2 ^ 64)), src := x.src, late := x.till, last := if !lg || cf.d.P.win == 0 then 0 else ((List.range (x.till + 1)).filter (cf.d.hs.exp · ≤ x.till)).length }
/-- txs that spend a note or coin found on the chain -/
def spentK (k : Ks) (ch : List Bk) : List (W × List Nat × List (Lane.Out Nat)) := ch.flatMap fun b => if b.found.isSome then b.txs else (thin cf k (ch.flatMap (scan cf k)) b).txs
def linesK (k : Ks) (l : List Nt) (ch : List Bk) : List (W × List (To W)) := let S := setup cf X
  let lg := ch.flatMap fun b => let t := if b.found.isSome then b else thin cf k (ch.flatMap (scan cf k)) b; t.log
  l.map (fun n => (n.id cf.d, match n with
    | .coin _ e => [OnceLinks.toL S ⟨0, e.v, e.d, e.w⟩]
    | _ => ((lg.find? fun y => !y.sent && y.id == n.id cf.d).map (·.to)).getD [])) ++ (lg.filter (·.sent)).map fun y => (y.id, y.to)
abbrev Evd := (Nat × W) × OnceLinks.Tb × List W      -- ideal evidence: anchor, witnesses, coins
def formK : Wi → OnceLinks.Form
  | .inr x => ⟨none, [], x, [], []⟩
  | .inl w => let e : Evd := (dec w.ev).getD ((0, .z), [], [])
    ⟨(bodyOf cf.d w).map (·, ancOfW cf.d w), e.2.1, w.sec.head?.bind (dec ·.2), [], e.2.2⟩
/-- Check: true facts, on signatures in hand -/
def checkK (a : AK) (y : Plan W) (sg : List (Nat × Sg)) (w : Wi) : Bool := let F := formK cf w; let n := if F.y.any (cf.d.nb ·.1.branch) then (cf.d.up.map (·.1)).getD 0 else 0
  F.co.length == F.tb.length && F.tb.all (fun z => (Pack.facts cf.d.o (OnceLinks.br (setup cf X) n).par F.y.toList).contains z.1 && F.tb.lookup z.1 == some z.2) && (OnceLinks.proved (setup cf X) n F.tb F.y.toList).any (·.all fun s =>
    if y.q.tau.isSome then s.1 == X.KG y.tmp else sg.any fun g => a.ks[g.1]?.any (·.1 == s.1) && g.2.ss.any (·.2 == s.2))
/-- the program's make with ideal proofs; a delegate's bytes pass if the box says so -/
def makeK (o : Ora) (k : Ks) (q : ConsentProgram.File W Pl Sg Wi) (f : Fm cf.d) (b : Option ByteArray) (co : W) : Option Wi := match q.plan.plan, f.pack, k[q.plan.act.acct]? with
  | some y, some p, some a => let r := rows cf; let g := if y.q.tau.isSome then enc ((solo cf.d.o y.tmp (X.KG y.tmp)).rows cf.d.o r cf.dq [0]) else (sigBytes cf r a q.plan y q.sigs).1
    let tb : OnceLinks.Tb := (show OnceLinks.Tb from f.tab).map fun | (.s x, .s w) => (.s x, .s { w with auth := (rowsK (cf.of y) g x.k.toNat).1 }) | z => z
    if b.all fun b => (o.call 'V' [b, enc (jobF f)]).isSome then Option.filter (checkK cf X a y q.sigs) <| some (.inl (f.wire p.1 (enc (((p.1.head?.map (·.2)).getD (0, .z), tb, tb.map fun z => hh "leaf" [key cf.d.o a.vr 8 0, co, b3 (enc z)]) : Evd)))) else none
  | _, _, _ => f.sec.map .inr
/-! The engine. -/
abbrev Em := Nat × List (Hdr × ByteArray) × Nat
structure Eg where (on : Bool) (ids : List W) (ch : List Bk) (lie : Option Ora)      -- newest first
def egTake (e : Eg) (x : Hdr × ByteArray) : Option Eg := if x.1.parent == e.ids.headD initId then (readF cf x.1 x.2 e.ch).map fun b => { e with ids := x.1.id :: e.ids, ch := b :: e.ch } else none
def Eg.cut (e : Eg) (f : Nat) : Eg := { e with ids := e.ids.drop (e.ids.length - f), ch := e.ch.drop (e.ch.length - f) }
def laneK (e : Eg) : Option (List OnceLinks.Hdr × Em) → Eg × List (List (Nat × W)) × List (Nat × Hdr × ByteArray × Bool)
  | none => (e, if e.on then [locator e.ids.reverse.toArray] else [], [])
  | some (hs, f, bs, _) => match (bs.foldlM (egTake cf) (e.cut f)).filter fun y => e.on && f ≤ e.ids.length && e.ids.length < y.ids.length && bs.all (hs.contains <| hxK ·.1) with
    | some y => (y, [locator y.ids.reverse.toArray], bs.zipIdx.map fun x => (f + x.2, x.1.1, x.1.2, true)) | none => (e, [], [])
def oraK (e : Eg) (hs : List OnceLinks.Hdr) (sg : HushGames.Sigs W) (pf : Bool) : Ora := let d := cf.d; let a := archM d (blks e.ch)
  let t : Ora := { work := fun h => hs.contains (hxK h), lok := sg.contains, ver := fun k m _ => sg.contains (k, m), call := fun _ _ => if pf then some [] else none
                   anc := (a.ancs[·]?), find := a.find d.o d.P, row := fun w g => (d.H.files d.P a.views)[w]?.bind (d.H.row · g), front := fun n => (a.ancs[n]?.filter fun _ => n == a.st.n).map (n, a.st.fr, ·.hr) }
  e.lie.elim t fun l => { t with anc := l.anc, find := l.find, row := l.row, front := l.front }
def give (c : List OnceLinks.Blk) (g : List (Nat × W)) : Nat × List OnceLinks.Blk := let r := c.reverse; let f := ((g.find? fun x => r[x.1 - 1]?.any fun b => (unhxK b.1).id == x.2).map (·.1)).getD 0; (f, (r.drop f).take 256)
/-! The device. -/
def sdK (s : W) : Sd := ⟨s.toNat, OnceLinks.KL (setup cf X), X.sign⟩
def sigsK (x : Rq) (g : Sg) : HushGames.Sigs W := g.ss.map (x.c.key, ·.2) ++ g.ls.flatMap fun s => (x.sec.bind fun z => TransparentLane.laneMsg FixedLane.cz x.y z g.tx ((x.q.map (toInt ·.hd.vbal)).getD 0) s.1.2).toList.map fun m => (W4.ofNat s.1.1, W4.ofNat m)
def cardW (c : Card W) : List W := [.ofNat c.single.toNat, c.label, ⟨c.t, 0, 0, 0⟩, .ofNat c.n, .ofNat c.place, c.root, c.vr, c.key, c.lz]
def wins (b : ByteArray) : List W := (List.range b.size).flatMap fun i => (toWords (b.extract i (i + 32))).take 1      -- every 32 bytes in a row
deriving instance DecidableEq for Hdr
instance : DecidableEq (ConsentProgram.Msg (env cf st) Em) := fun a b => by cases a <;> cases b <;> first | exact isTrue rfl | (simp only [ConsentProgram.Msg.blocks.injEq, ConsentProgram.Msg.proved.injEq, ConsentProgram.Msg.aux.injEq, ConsentProgram.Msg.eng.injEq]; infer_instance) | exact isFalse nofun
@[reducible] def linkK : ConsentProgram.Link (netW cf X) (env cf st) where
  up := id; dn := id; hx := hxK; ro g y := (y.r (cf.for g 0), if y.zk.isEmpty then none else y.tx (cf.for g 0)); unro r := { ks := r.1.ks, cs := r.1.cs, zk := (r.2.map (·.keys)).getD [], ord := [] }
  fn0 g b := let c := cf.for g b; ⟨tag c st, if st then readS c else readF c, Act.ok c, Act.fits c, Act.key c, build c (ccE · (rows c) c.dq), prove c (if st then hyS else hyF), ros1 c, fit c, keysR c,
    fun x => if c.n == 1 && !x.c.single then 999 else cdAcct x, keys1 c⟩      -- env's, by env_eq
  kid := diskKey
  act := actK cf X; choice k s j := (k.findIdx? (·.au == s)).map (· + 16 * (j % 16)); aid i := .ofNat (min i (2 ^ 64)); unaid := W4.toNat
  held k l := k.zipIdx.map fun a => (a.1.au, (l.filter (·.acct == a.2)).map fun n => (n.id cf.d, n.v)); sent k ch := (spentK cf k ch).map (·.1); lines := linesK cf X
  form := formK cf; serv _ := none; make o k q f b _ co := (makeK cf X o k q f b co, [])
  Eg := Eg; Adv := Eg; Em := Em; Get := List (Nat × W); adv0 := ⟨false, [], [], none⟩; boot _ a := { a with on := false }; disk := id; hint e _ := e
  start e _ ids := { e.cut (min e.ch.length ((ids.toList.zip e.ids.reverse).takeWhile fun x => x.1 == x.2).length - 1) with on := true }
  lane e _ := laneK cf e; loc := locator; ora e hs sg pf := oraK cf e hs sg (!pf.isEmpty)
  serve c g := let y := give c g; let l := y.2.map fun b => (unhxK b.1, rawOf b); (y.2.map (·.1), [], if st then .eng (y.1, l, c.length) else .blocks y.1 l c.length); bound := (19, 16)
  dev s q co := let c := cf.for q.1 0; let z := sdK cf X s; match q.2 with
    | .one i => (dOne c z i).map fun y => (y.1, .card y.2, []) | .leaf => (dLeaf c z).map fun y => (y.1, .part false y.2, []) | .share r => (dShare c z r).map fun y => (y.1, .part true y.2, [])
    | .enrol r => (dEnrol c z r).map fun y => (y.1, .card y.2, []) | .shw d x => (dShw c z d x).map (·, .shown, []) | .press i x => (dPress c z x co).map fun y => (y.1, .pressed i y.2, sigsK x y.2)
  about x := txOf cf x.q x.sec; ins x := (x.q.toList.flatMap fun q => (q.acts true).map (·.cm cf.d.o)) ++ x.sec.toList.flatMap (·.ins.map (coinW ·.id))
  reqW q := match q.2 with | .share r | .enrol r => wins (enc r) | .shw d x => wins (enc (d, x)) | .press i x => wins (enc (i, x)) | _ => []
  tags q := match q.2 with | .shw d _ => [(cardW d.c, d.en)] | .press _ x => [(cardW x.c, x.en)] | _ => []
  gave | .card d => [d.en] | _ => []
  repW | .part _ x => wins (enc x) | .card d => wins (enc d) | .pressed i g => wins (enc (i, g)) | .shown => []
/-- the link's program is env, at the host's dials -/
theorem env_eq (g : HushGames.Cfg (netW cf X)) : (linkK cf X st).env g = env { cf.for g.grp g.born with till := g.upto, me := g.me } st := by
  unfold ConsentProgram.Link.env; congr 1
def readK : ConsentProgram.Read (N := netW cf X) (E := env cf st) := ⟨(·.map AK.key), fun g c b => let e := cf.for g.grp g.born; let h := unhxK b.1
  if st && c.length < g.born then ⟨h.id, h.anc, [], [], [], [], 0, none, [], []⟩ else let r := (OnceLinks.next (setup cf X) (OnceLinks.state _ c) b).map (·.2); let lb : ByteArray := ⟨b.2.2.toArray⟩
    keep e h (addM cf.d.o (((r.map (·.1)).getD []).map (·.map fun y => if st then (y.1, y.2.1, .z) else y)) ((r.map (·.2)).getD []) lb) lb c.length, (·.1.anc)⟩
end WalletNet.PlanLaws
