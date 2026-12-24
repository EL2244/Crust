import LedgerRules.Wallet
/-! The recursive design as an instance of the games' syntax. The disk is Unit. -/
namespace LedgerRules.ChainCircuits
variable {W : Type}
def dn (x : U) : Doc W := .n x.toNat
def db (b : Bool) : Doc W := .n b.toNat
def dl (f : α → Doc W) (l : List α) : Doc W := .list (l.map f)
def dPath (p : Path W Bool) : Doc W := dl (fun s => .cons (db s.1) (.w s.2)) p
def dRow (r : Row W U Bool) : Doc W := .list [.ws r.ws, dl dn r.ns, dl db r.bs, dPath r.path]
def dLink (l : Link W U Bool) : Doc W := .list [.ws [l.rk, l.b, l.rho], dl dn [l.s, l.x1], db l.owed]
def dPos (p : Pos W U Bool) : Doc W := .list [db p.sp, db p.r, db p.vt, dn p.v, .ws [p.o, p.x, p.z, p.f, p.t], dPath p.path, dRow p.row]
def dVW (w : VWit W U Bool) : Doc W := .list [.ws [w.rt, w.hr, w.sp, w.al, w.rho, w.tr, w.gr, w.kF], db w.nw, db w.cu, db w.bd,
  dl dn [w.e, w.x1, w.w, w.cap, w.db], dl dPos w.pos, dLink w.prev, dl dRow w.hist]
def dLW (l : LWit W U Bool) : Doc W := .list [.ws [l.low, l.rt, l.hr, l.sp], dn l.e, dPath l.path]
def dWit : Wit W → Doc W
  | .v ls w => .tup 0 [dl dLW ls, dVW w]
  | .s w => .tup 1 [.ws [w.au, w.al, w.rest], .ws w.blinds, dn w.lo, dn w.hi, dl dRow w.auth]
  | .d => .tup 2 []
def dFact : Fact W → Doc W
  | .v x => .tup 0 [.ws [x.anc, x.Ap, x.A, x.u, x.cmF, x.d0, x.d1], dl db [x.first, x.last, x.hasU, x.don], dl dn [x.vbal, x.fee, x.x],
      dl (fun g => .cons (db g.1) (.ws [g.2.1, g.2.2])) x.g]
  | .s x => .tup 1 [.ws [x.A, x.m, x.Ap], dn x.k]
  | .d i l => .tup 2 [.n i, .ws l]
def dNote (n : Note W) : Doc W := .cons (dn n.v) (.ws [n.pk, n.psi, n.rcm])
def dHd (h : Hd W) : Doc W := .list [dl dn [h.n, h.vbal, h.branch, h.till], .n h.coin, .w h.lane, .ws h.As, .ws h.memo]
def dBody (b : Body W) : Doc W := .list [dHd b.toHd, dn b.x, dn b.fee, .w b.cmF, dl (fun g => .ws [g.1, g.2]) b.pairs]
def dEnt (y : Body W × Nat × W) : Doc W := .list [dBody y.1, .n y.2.1, .w y.2.2]
def dPack (p : Pack W) : Doc W := .bag (p.map dEnt)
def dBlk (b : Blk W) : Doc W := .set (dl dPack b)
def dSt (f : X → Doc W) (s : St W X) : Doc W :=
  .list [.n s.n, s.fr.doc, s.spf.doc, dl (fun y => .cons (.n y.1) (.w y.2)) s.ancs, f s.hs, .ws s.last]
def dAct (a : Act W) : Doc W := .list [db a.sp, dNote a.nt, .w a.th, dl dRow a.vr.toList]
def dCell (c : Cell W) : Doc W := .list [dl dAct c.acts, .ws c.blinds, .ws [c.z, c.rho], dl dn [c.s, c.x1], db c.owed,
  dl (fun f => .list [.w f.1, .w f.2.1, dn f.2.2.1, dn f.2.2.2]) c.fee.toList]
def dSReq (q : SReq W) : Doc W := .list [dHd q.hd, .n q.lo, .ws q.tau.toList, dl dCell q.cells,
  dl (fun c => .list [.n c.j, .n c.i, dLink c.lk, .ws c.as, dNote c.nt, .w c.th]) q.conds]
def dHX (y : HX W) : Doc W := .list [.w y.1, .n y.2.1, db y.2.2]
def dDraft (d : Draft W) : Doc W := .list [dHd d.hd, .ws [d.ck, d.au, d.tr, d.gr, d.rho, d.chg], dl dn [d.w, d.cap, d.x1, d.db], .ws d.rc.toList, db d.bz, .ws d.sds,
  dl (fun a => dl (fun y => .list [dAct y.1, .w y.2.1, dHX y.2.2]) a.toList) d.acts]
def dPlan (p : Plan W) : Doc W :=
  .list [dDraft p.dr, dSReq p.q, .ws [p.au, p.tmp], dl (dl dHX) p.hx, dLink p.prev, db p.nw]

variable [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth)
/-- the key by which the entries of a pack are sorted: txid first -/
abbrev kS (y : Body W × Nat × W) : Doc W := .cons (.w (y.1.m o P)) (dEnt y)
abbrev kP (p : Pack W) : Doc W := .bag (p.map (kS o P))
/-- what the V witnesses of a body say it does -/
def moves (b : Blk W) (look : Fact W → Option (Wit W)) (t : Body W) : Moves (Note W) W :=
  let anc := ((b.flatten.find? (·.1 == t)).map (·.2.2)).getD (zero o); let A := val o
  let ws := (List.range t.As.length).filterMap fun k => let x := t.vpub o P anc k
    match look (.v x) with | some (.v _ w) => some (x, w) | _ => none
  let ps := ws.flatMap fun (x, w) => (x.g.zip w.pos).filterMap fun q => if q.1.1 && !q.2.isV A P then some (q.1.2.1, w.rho, q.2) else none
  ⟨ps.filterMap fun (_, rho, p) => if p.sp then some ⟨p.y A P rho, p.f, p.t, p.v⟩ else none,
   ps.filterMap fun (g, _, p) => if p.sp then none else some (g, p.v.toNat),
   ws.filterMap fun (x, w) => if x.last then some (x.cmF, (w.w - x.fee).toNat) else none⟩

/-- a V job, without what the prover reads from the chain -/
def dJob (x : VPub W U Bool) (w : VWit W U Bool) : Doc W := let z := zero o
  .cons (dFact (.v { x with anc := z })) (dVW { w with rt := z, hr := z, sp := z, hist := [], pos := w.pos.map ({ · with path := [] }) })
/-- Games run with the signature box. low: a word's low limb (0 on terms). -/
def coreAt (low : W → U) (ar : List (Blk W) → Arch W (Hs.S W)) : Core W where
  Note := Note W; Tx := Body W; Pack := Pack W; Blk := Blk W; St := St W (Hs.S W); Fact := Fact W; Wit := Wit W
  Op := W × LWit W U Bool; PK := PK W; Plan := Plan W; SReq := SReq W; Part := Unit; Disk := Unit; Ask := List (Nat × W)
  E := P.E; lag := P.lag + 1; bound := (4 * P.dH + 16, 8); early := Hs.early; kept := Hs.kept; maxActs := P.maxN; maxMemo := 32768; maxValue := P.MAX.toNat
  maxEpoch := min (Hs.cap + 1) (2 ^ (P.dH - P.lgE) - 2); keep := if P.win = 0 then none else some P.win.toNat; tagOf _ _ b := b.x.toNat
  docNote := dNote; docTx := dBody; docPack := dPack; docBlk := dBlk; docSt := dSt Hs.doc; docWit := dWit
  docOp x := .cons (.w x.1) (dLW x.2); docPK k := .ws [k.au, k.bl, k.nk, k.hk]; docPak k := .ws [k.hd o, k.nk]
  docPlan := dPlan; docSReq := dSReq
  docPart _ := .nil; docDisk _ := .nil; docAsk q := dl (fun j : Nat => .n j) ((q.map (·.1 / 3)).mergeSort); docFact := dFact
  sk sd _ := o.H DomainTagNumber.key [sd]; pak := pak o box; pk := PK.pk o P; owner := (·.pk); value := (·.v.toNat)
  nid := Note.cm o; atFee := atFee; cls n := o.H DomainTagNumber.dig [n.rcm, n.psi]
  init := genesis o P Hs
  apply s b := (apply o P Hs s b).toOption.map fun s => (s, b.flatMap (Pack.facts o P), [])
  txs b := b.flatten.map (·.1)
  head b := ⟨b.m o P, toInt b.vbal, b.fee.toNat, b.memo, ⟨b.coin, b.till.toNat⟩⟩
  R := R o P Hs box; postF := postF o P; post := post o P; store ch := (ar ch).store o P Hs; rowKey := rowKey o; want := id
  moves := moves o P; sign := sign o P box fun _ => SReq.plain
  disk0 := ()
  accept ks _ ch _ x := (accept o P Hs (ar ch) (ks x.1) x.2, ())
  part ks _ ch q co := ((draft o P ((ar ch).live o P Hs) ks ((ch.length - 1) / P.E) q (co 0)).bind fun d => d.close o P box low (.range d.acts.length)).map (·, (), ())
  join p l ord := if l.isEmpty then ({ p.dr with hd.memo := p.q.hd.memo }.close o P box low ord).map (fun r : Plan W =>
    { r.shut o with dr.sds := if r.dr.bz then (p.dr.outs.zip r.dr.outs).flatMap fun y : Note W × Note W => [y.1.psi, y.2.psi] else [] }) else none
  sreq p _ := p.q
  closeOut p n := if p.dr.bz then ((p.dr.sds.zip (p.dr.sds.drop 1)).lookup n.psi |>.bind fun y => (p.q.acts false).find? (·.psi == y)).getD n else n
  made p f := (p.outs, (p.q.chg o P).toList.map (atFee · f))
  prove ks _ ch p _ _ fee d _ := (prove o P Hs (ar ch) (fun j => (ks (0, j)).nk) p [] fee (ch.length - d)).map fun x => (x.1, x.2, ())
  job ks ch p _ fee d := (dl (fun | .own (.v x) (.v _ w) => dJob o x w | _ => .nil)
    (((prove o P Hs (ar ch) (fun j => (ks (0, j)).nk) p [] fee (ch.length - d)).map (·.2)).getD []), [])
  ask ks _ ch y pl _ co := some (wants o P Hs (ks y.1) y.2 ((ar ch).born P (y.2.cm o)) pl co, ())   -- private reads in every mode
  serve _ _ _ := ([], none)
  absorb _ _ _ _ := ()
  packTxs k := k.map (·.1)
  claims k := (k.facts o P, [])
  agg ch op ks _ := (agg o P (ar ch) op ks).map fun x => (Doc.sortOn o.lt (kS o P) x.1, x.2)
  mkBlk _ ks := Doc.sortOn o.lt (kP o P) ks
abbrev core (low : W → U) : Core W := coreAt o P Hs low (arch o P Hs)
def design (P : Par) (two : Bool) (K : Nat) : Design := fun _ _ o => core o P (hGap P two K) fun _ => 0
/-- the refusal reasons that the design declares lax (Decl.lax) -/
def laxK : Nat := 32 + 64 + 256 + 2048
end LedgerRules.ChainCircuits
