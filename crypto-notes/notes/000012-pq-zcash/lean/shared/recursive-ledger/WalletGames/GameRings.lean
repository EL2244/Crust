import WalletGames.World
/-! Wallet games: what rings. Each 'ring g ok' is a clause of game g. -/
namespace LedgerRules.HushGames
variable {N : Net} {P : Prog N} (E : Env N) (w : World P)
def World.at (i : Nat) (f : Host P → Host P) : World P := { w with hosts := w.hosts.modify i f }
def Host.arms (h : Host P) (f : Arm N → Arm N) : Host P := { h with armed := h.armed.map f }
def Host.reset (h : Host P) : Host P := { h.arms ({ · with owe := none }) with fair := 0, passes := 0 }
def Host.quit (h : Host P) : Host P := { h.arms ({ · with owe := none }) with fair := h.fair - (1 + N.fin / P.bound.2), passes := 0 }
def need (P : Prog N) (l : Nat) : Nat := P.bound.1 + l / P.bound.2
def World.first (m : N.I) : Option (Rec P × Nat) := w.recs.zipIdx.find? fun r => r.1.use && P.about r.1.q == m
def worth (h : Host P) (born : Nat) (a : N.I) (c : Chain N) : List (N.I × Nat) := ((h.accs E w).filter (N.avk ·.1 == a)).flatMap fun k => (credit k.1 born c).map fun e => (e.1.id, e.1.to.2.1)
def held (h : Host P) (a : N.I) (c : Chain N) : List N.I := (worth E w h 0 a c).map (·.1)
/-- devices enough are on, the roster is at hand or can be made, the software knows the next block -/
def Host.able (h : Host P) : Bool := (h.upto == 0 || w.best.length + 1 < h.upto) && (h.g E).elim (h.on.contains 0) fun g => let k := (h.on.eraseDups.filter (h.who E · |>.isSome)).length
  (h.file || h.shown.isSome) && g.t ≤ k || k == g.mem.length && w.acts.all (·.src.all fun a => (g.key w).all (N.avk · != a)) && w.recs.all fun r => !r.lie || match r.scr with | some (.enrol l ..) => !r.yes || l != g.label | _ => true
def Host.ready (h : Host P) : Bool := h.able E w && (!h.ln.cold || need P w.best.length ≤ h.fair) && h.fresh w w.best &&
  0 < h.beat && 0 < w.now && h.shown.any (·.2.1 == w.now) && h.shown.any (·.1 == tipOf w.best) && P.tip h.st == tipOf w.best
def valid (c : Chain N) (f : N.Form) : Bool := (N.takes c f).any (sigOk E w)
def sub {α} [BEq α] (a b : List α) : Bool := a.all fun x => a.count x ≤ b.count x
/-- unpaid; lapsed, void or stopped here; a fork of depth fin may mine it -/
def loose (h : Host P) (c : Chain N) (a : N.I) (y : Nat × N.I) : Bool := (w.first y.2).any fun r => let i := P.ins r.1.q
  let t := ((w.recs.filter fun u => u.use && P.about u.q == y.2).map (·.till)).foldr max 0
  (t < c.length || h.ln.stop.contains y.1 && h.armed.all (·.id != y.1) || !sub i (held E w h a c) || N.row r.1.seen.length != N.row c.length && w.acts[y.1]? matches some (.pay _ false ..)) && t != 0 && !(mined c).any (h.ln.know.contains <| Prod.mk y.1 ·) &&
  (List.range (N.fin + 1)).any fun k =>
    c.length - k ≤ t && N.row r.1.seen.length == N.row (c.length - k) && sub i (held E w h a (c.drop k))
def onAsk (i : Nat) (h : Host P) (c : Chain N) (co : N.I) (m id : Nat) (q : P.Req) : World P :=
  let who := h.who E m; let s := (who.bind (devB E w · q N.gen)).map (·.1); let arm := h.armed.find? (·.id == id); let x := P.about q
  let keyS := match s with | some (.pay ..) | some (.addr ..) => false | some _ => true | none => arm.isNone
  let a := if keyS then none else arm.bind fun _ => w.acts[id]?; let new := !h.ln.know.contains (id, x)
  let key := (arm.filter fun _ => new && !h.ln.mix && !h.ln.cold && !keyS).map fun r => (tipOf c :: h.ln.nay ++ h.ln.sig.map (·.1), r.co, co, r.again, h.born :: h.ln.nay.length :: h.ln.words)
  let w : World P := w.ring .consent <| m < ((h.g E).map (·.mem.length)).getD 1 && if keyS then h.shown.isNone else arm.all (!·.ms.contains m) && match a, s with
    | some (.pay y ..), some (.pay z r) => r == 0 && z.fits y && arm.all (·.tx.all (· == x)) | some (.pay ..), none => arm.all (·.tx.all (· == x))
    | some (.addr y _), some (.addr z ..) => y == z | some (.addr ..), none => true | _, _ => false
  let w : World P := w.at i (·.arms fun r => if r.id == id then { r with ms := m :: r.ms } else r)
  let w : World P := w.ring .keys <| (!(a matches some (.addr ..)) || who == some h.own) && s.all fun | .addr _ _ f _ => N.cur c.length f && h.fresh w c | _ => true
  let w : World P := w.ring .once <| !new || h.ln.mix || !arm.any (·.again) || !(a matches some (.pay ..)) || h.ln.know.all fun y =>
    !loose E w h c ((a.bind (·.src)).getD x) y || (w.first y.2).all fun r => (P.ins r.1.q).any (P.ins q).contains
  let w : World P := w.ring .live <| !new || h.ln.mix || !(a matches some (.pay ..)) || (locked w h c.length fun r => r.id != id && h.ln.know.contains (r.id, P.about r.q) &&
    N.row r.seen.length == N.row c.length && sub (P.ins r.q) (held E w h ((a.bind (·.src)).getD x) c)).all (!(P.ins q).contains ·)
  let w : World P := w.ring .live <| match a, s with | some (.pay y _ true _), some (.pay z _) => (w.first x).isSome || min y.till (c.length + 4 * N.life) ≤ z.till + 8 | _, _ => true
  let owe : Option Nat := s.bind fun | .pay z _ => if h.ready E w && (w.first x).isNone && (keyOf E w z.src).any (fun k => k.2.1.all fun p => w.means.contains (p, id)) then some (min z.till (c.length + N.life)) else none | _ => none
  let w : World P := match a with
    | some (.pay y _ long _) => (w.ring .quiet <| h.fresh w c && sub (P.ins q) (held E w h y.src c) && (P.ins q).length ≤ N.maxIn && (w.first x).all (fun r => (P.ins r.1.q).isPerm (P.ins q)) &&
        (long || h.ln.mix || match s with | some (.pay z _) => z.till ≤ c.length + N.life + 8 | _ => true) &&
        w.recs.all fun r => key.isNone || r.key != key || r.id != id || r.know != h.ln.know || (P.ins r.q).isPerm (P.ins q)).at i fun h =>
        { h.arms fun r => if r.id == id then { r with tx := x, owe := r.owe <|> owe, t0 := if r.owe.isNone then c.length else r.t0 } else r with ln.stop := h.ln.stop.filter (· != id), ln.nay := h.ln.nay.filter (· != x), ln.sh := if new then (x, tipOf c) :: h.ln.sh else h.ln.sh, once := if h.ln.know.all (·.2 != x) && !h.ln.mix then x :: h.once else h.once.filter (· != x), ln.know := if new then (id, x) :: h.ln.know else h.ln.know }
    | _ => w
  { w with recs := w.recs ++ [⟨i, m, id, who, q, s, false, a matches some (.pay ..), h.ln.know, c, key, none, false, false, 0⟩] }
def onSend (i : Nat) (h : Host P) (c : Chain N) (f : N.Form) : World P :=
  let x := N.txid (N.tx f); let p := h.armed.find? fun r => w.asked r.id x && r.tx.all (· == x)
  let key := (p.filter fun _ => !h.ln.mix).bind fun y => match w.acts[y.id]? with
    | some (.pay a lane long _) => if lane && N.pub (N.tx f) == 0 then none else some ((tipOf c :: (h.ln.sh.filter (·.1 == x)).map (·.2)).map (true, ·),
        N.pub (N.tx f) :: ([lane.toNat, if long then a.till else 0, min a.cap (N.top f)] ++ N.count f).map Int.ofNat) | _ => none
  let w := (w.ring .consent (p.isSome && !(w.pressed x).isEmpty)).ring .quiet <| h.fresh w c && valid E w c f && (w.first x).all (fun y => (N.spends f).isPerm (P.ins y.1.q)) &&
    w.forms.all fun g => (key.isNone || g.1 != key || N.shape g.2 == N.shape f) && (N.txid (N.tx g.2) == x || (N.coins f).all (!(N.coins g.2).contains ·)) &&
      (N.salt f).all fun a => (N.salt g.2).all fun b => a.1 != b.1 || a.2 == b.2
  let fee := N.fee f; let n := h.armed.countP fun r => w.asked r.id x && r.tx.all (· == x)
  World.at { w with forms := (key, f) :: w.forms } i fun h => Host.arms { h with ln.stop := h.ln.stop.filter (some · != p.map (·.id)), ln.sh := (x, tipOf c) :: h.ln.sh } fun r => if p.all (fun y => y.id != r.id) then r else
    let good := valid E w w.best f && (!(c.take P.bound.1).all N.full || r.top < fee || N.top f ≤ fee || match w.acts[r.id]? with | some (.pay a lane ..) => lane || a.cap < 2 * fee | _ => true)
    { r with tx := if n == 1 then some x else r.tx, top := max r.top fee, t0 := if good then w.best.length else r.t0 }
def onShow (i : Nat) (h : Host P) (c : Chain N) (t : N.I) (bal : List (N.I × List (N.I × Nat))) (sent : List N.I) (fs : List (Nat × Fate)) (ls : List (N.I × List (To N.I))) : World P :=
  let ks := h.accs E w; let s0 := ks.flatMap (spentBy ·.1 0 c); let paid (id : Nat) := (mined c).any (w.asked id)
  let w := w.ring .show <| t == tipOf c && t == P.tip h.st && h.fresh w c && !ks.isEmpty && (bal.map (·.1)).isPerm (ks.map (N.avk ·.1)) &&
    bal.all (fun y => sub (worth E w h h.born y.1 c) y.2 && sub y.2 (worth E w h 0 y.1 c)) &&
    (ks.flatMap (spentBy ·.1 h.born c)).all sent.contains && sent.all s0.contains &&
    fs.all (fun y => fs.lookup y.1 == some y.2 && (y.2 != .paid || paid y.1) && (y.2 != .dead || h.ln.mix || h.ln.know.any (·.1 == y.1))) && h.ln.know.all fun y => !(mined (c.take (c.length - h.born))).contains y.2 || w.till y.2 + N.fin < c.length || (fs.lookup y.1).all (· == .paid)
  let w := w.ring .told <| (ks.all fun k => (credit k.1 h.born c).all fun e => ls.lookup e.1.id == some [e.1.to]) &&
    sent.all fun x => (w.pressed x).isEmpty || (w.pressed x).any fun z => (ls.lookup x).any fun y => (y.filter (·.2.1 != 0)).isPerm (z.2.to.filter (·.2.1 != 0))
  let d := h.ln.know.filter fun y => (fs.lookup y.1).all (· == .dead) && !(mined c).contains y.2
  let w := w.ring .show <| d.all fun y => !(mined w.best).contains y.2
  World.at { w with dead := d.map (·.2) ++ w.dead } i ({ · with shown := (t, w.now, sent, fs) })
def emit (i : Nat) (co : N.I) (w : World P) (o : Out N P.Get P.Req P.Job) : World P := match w.hosts[i]? with
  | none => w | some h => let c := (w.chain (P.tip h.st)).getD []
    match o with
    | .get s x => w.at i fun h => if s = 0 then { h with gets := h.gets ++ [x] } else h
    | .ask m id q => onAsk E w i h c co m id q | .send _ f => onSend E w i h c f | .show t b s fs ls => onShow E w i h c t b s fs ls
    | .job d x => (w.ring .consent <| h.armed.any fun r => r.tx.all (· == P.jobTx x) && w.asked r.id (P.jobTx x) &&
        match w.acts[r.id]? with | some (.pay _ _ _ v) => v == some d | _ => false).ring .quiet <| h.fresh w c && c.length ≤ w.till (P.jobTx x) &&
        (w.first (P.jobTx x)).all fun r => (w.pay r.1.id).any fun a => sub (P.ins r.1.q) (held E w h a.src c)
    | .serv s x => (w.ring .consent (h.ln.opt.contains s || h.ln.mix && w.acts.contains (.serv s))).ring .quiet <| h.fresh w c && (N.lists x).all fun y => c.all (!N.shows · y) && (h.accs E w).all fun k => !(N.view k.1).contains y
    | .keep r => { w.ring .keys (((h.g E).bind (·.key w)) == some (N.many r)) with vault := ((h.own, h.grp.getD 0), r) :: w.vault }
    | .say _ => w
/-- after a step: what servers saw, the outputs, the disk -/
def close (i : Nat) (co : N.I) (h : Host P) (old : N.I) (tok : Option (Tok P)) (os : List (Out N P.Get P.Req P.Job)) : World P :=
  let t := P.tip h.st; let v := os.filterMap fun | .get s x => some (s, Sum.inl x) | .serv s x => some (s, .inr (N.size x)) | _ => none
  let loud := tok.isNone && (!v.isEmpty || t != old); let tok := if loud then some .start else tok
  let hd := ((w.chain t).bind (·.head?)).any (h.heard.contains <| N.hdr ·)
  let got := ((h.gots.lookup t).filter fun _ => h.shown.isSome) <|> if hd then some w.now else none
  let g := { h with began := h.began || loud, got := got, gots := got.toList.map (t, ·) ++ if h.shown.isSome then h.gots else [] }
  let g := if t == old || (w.chain t).all (fun c => under c w.best || (h.shown.bind (w.chain ·.1)).all (weight c ≤ weight ·)) then g else g.arms ({ · with owe := none })
  let g := tok.elim g fun k => { g with ln.pub := (w.now, co, k) :: g.ln.pub, ln.said := (t, v) :: g.ln.said }
  let w := w.ring .quiet <| !(loud && h.began) && (g.ln.mix || g.ln.edit || w.snaps.all fun s => s.ln.mix || s.ln.edit || s.ln.pub != g.ln.pub || s.ln.said == g.ln.said)
  let w := os.foldl (emit E i co) { w.ring .show (w.chain t).isSome with hosts := w.hosts.set i g }
  { w with snaps := w.snaps ++ w.hosts[i]?.toList, files := w.files ++ (P.disk h.st).1 }
/-- the debt of LIVE that an act opens -/
def debt (h : Host P) (id : Nat) (a : Act N.I) (unsure : Bool) : Option Nat := let l := w.best.length
  if h.ready E w then match a with
    | .pay x lane .. => let old := w.recs.filter fun r => r.use && l ≤ w.till (P.about r.q) + N.fin + 1
      let has (y : Option N.I) : Bool := (w.recs.all fun r => !r.yes || r.id != id || r.pay.isNone || r.round != w.told.count id || y == some (P.about r.q)) &&
        ((h.g E).map (·.t)).getD 1 ≤ (h.on.eraseDups.filterMap (h.who E)).countP fun p => w.means.contains (p, id) || y.any fun y => h.ln.sig.contains (y, p)
      let can (f) (o) := if has none && (h.accs E w).any fun k => N.avk k.1 == x.src && afford w h k.1 x lane f o then some (l + N.life) else none
      match (old.filter fun r => r.id == id && h.ln.mix ||  r.id == id && h.ln.know.contains (id, P.about r.q)).getLast? with
      | some r => let y := P.about r.q; if h.ln.mix || !sub (P.ins r.q) (held E w h x.src w.best) then none else
        if l ≤ w.till y && (w.first y).all (N.row ·.1.seen.length == N.row l) then (if has y then some (min (w.till y) (l + N.life)) else none) else
        if old.all fun u => (P.ins u.q).isPerm (P.ins r.q) && u.id == id then can (fun _ => false) (P.ins r.q).contains else none
      | none => if !unsure || old.all fun u => (mined w.best).any (fun m => m == P.about u.q || h.ln.know.contains (u.id, m)) ||
          (List.range (N.fin + 2)).all fun k => !sub (P.ins u.q) (held E w h x.src (w.best.drop k)) then can (fun _ => true) fun _ => true else none
    | .addr .. => if w.means.contains (h.own, id) && h.on.any (h.who E · == some h.own) then some (l + N.life) else none | _ => none
  else none
def feed (i : Nat) (co : N.I) (w : World P) (x : In N P.Msg P.Req P.Rep) : World P := match w.hosts[i]? with
  | none => w | some h =>
    let h : Host P := if h.last + N.gap < w.now then { h.reset with armed := [], ln.words := 3 :: h.ln.words, last := w.now } else { h with last := w.now }
    let h : Host P := match x with
      | .act _ (.serv s) .. => { h with ln.opt := s :: h.ln.opt }
      | .act id a g _ => let r : Arm N := ⟨id, none, g, co, debt E w h id a g, w.best.length, 0, []⟩
        { h with armed := r :: h.armed.filter (·.id != id), ln.words := 4 * id :: h.ln.words }
      | .drop id => { h with armed := h.armed.filter (·.id != id), ln.stop := id :: h.ln.stop, ln.words := (4 * id + 1) :: h.ln.words } | .stale => { h with ok := w.now }
      | .rep m q r => let d := ((h.ln.know.filter fun y => r.isNone && h.grp.isNone && y.2 == P.about q && !h.ln.sig.contains (y.2, h.own) &&
          w.recs.any fun u => u.no && u.use && P.about u.q == y.2).map (·.1))
        { h.arms fun a => if d.contains a.id then { a with owe := none } else a with
          ln.sig := ((h.who E m).filter fun _ => r.isSome && h.shown.isSome && h.ln.know.any (·.2 == P.about q)).toList.map (P.about q, ·) ++ h.ln.sig,
          ln.nay := if r.isNone && h.grp.isNone && h.once.contains (P.about q) && (devB E w h.own q N.gen).any (·.1 matches .pay ..) then P.about q :: h.ln.nay else h.ln.nay }
      | .net _ hs .. => { h with heard := hs ++ h.heard } | _ => h
    let y := P.step h.st w.now co x
    close E w i co { h with st := y.1 } (P.tip h.st) (match x with | .net s a b m => some (.net s a b m) | .tick => some .tick | .stale => some .stale | .act _ (.serv s) .. => some (.opt s) | _ => none) y.2
/-- the device reads request k, its user decides -/
def answer (k : Nat) (co : N.I) (no : Bool) : World P := match w.recs[k]? with
  | none => w | some r => match r.who.filter fun _ => r.ans.isNone with
    | none => w | some p => let d := devB E w p r.q co; let y := d.filter fun y => !no && approves E w p r.id y.1; let sd := E.seeds.getD p N.gen
      let out (l : List N.I) := y.all fun y => l.all fun z => (P.reqW r.q).contains z || !(P.repW y.2.1 ++ y.2.2.flatMap fun g => [g.1, g.2]).contains z
      let use := y.any fun | (.pay .., _) | (.addr .., _) => true | _ => false
      let w := w.ring .consent (d.map (·.1) == (devB E w p r.q N.gen).map (·.1))
      let w := w.ring .hush <| out (N.secret sd (E.grps.map (·.label))) && (!use || out ((accs E w).flatMap (N.view ·.1)))
      let w := w.ring .keys <| y.all fun
        | (.one i a, _) => a == N.avk (N.one sd i) | (.addr _ f s _, _) => N.fpOf s == f && ((w.acts[r.id]?.bind (·.src)).bind (keyOf E w)).any (N.owns ·.1 s)
        | (.enrol l a .., _) => (P.ros r.q).any fun R => N.avk (N.many R) == a && (List.range E.seeds.length).all fun u => (w.joined u l).all fun z => z.1 != a || z.2 == some (N.many R)
        | _ => true
      let hs := w.hosts.zipIdx.map fun (h, i) => if no && !r.back && i == r.h then { h.reset with on := h.on.filter (r.pay.isSome || · != r.m) } else h.arms fun a =>
        if use && a.id == r.id && (r.pay.isSome || r.lie || p == h.own) && (r.lie || r.back || i != r.h || r.pay.isNone) then { a with owe := none } else a
      { w with recs := w.recs.set k { r with scr := d.map (·.1), ans := some (y.map (·.2)), no := d.isSome && no, round := w.told.count r.id }, means := if use then w.means.filter (· != (p, r.id)) else w.means, hosts := hs }
def lossOk (c : Chain N) (b : N.Blk) (k : Acc N) (y : N.Tx × Box N) : Bool := let x := N.txid y.1
  let ps := if (mined (b :: c)).count x == 1 then w.pressed x else []
  let gone := (y.2.map (·.1)).filter (N.hit k.1 c b y.1); let new := (N.made k.1 c b y.1).filter fun i => y.2.all (·.1.id != i.id); let fall := sumV gone - sumV new
  let quo := k.2.2 ≤ k.2.1.countP fun p => ps.any fun z => z.1.who == some p && z.2.src == N.avk k.1
  (quo || gone.isEmpty) && ps.all fun z => let due := z.2.to.filter fun t => t.2.1 != 0 && z.2.strs.any fun s => N.fpOf s == t.1 && N.owns k.1 s
    sub due (new.map (·.to)) && (z.2.src != N.avk k.1 || fall + (due.map fun t => (t.2.1 : Int)).sum ≤ z.2.cost && new.countP (fun e => e.to.2.1 != 0 && e.kind == 0) ≤ due.length + 3 && z.2.total.all fun t => sumV gone ≤ t) &&
    c.length ≤ z.1.till && N.pub y.1 == z.2.out
/-- x was asked for first; the copy that asked for y had lost it, and held a chain without x that could still come to hold it -/
def onceOk (x y : N.I) : Bool := x == y || ((w.pressed x).all fun a => (w.pressed y).all fun b => a.1.id != b.1.id || a.1.round != b.1.round) && (List.range w.acts.length).all fun id => !w.asked id x || !w.asked id y ||
  let f (m : N.I) := w.recs.zipIdx.find? fun r => r.1.use && r.1.id == id && P.about r.1.q == m
  match f x, f y with
  | some u, some v => v.2 < u.2 || !v.1.know.contains (id, x) && !(mined v.1.seen).contains x && v.1.seen.length ≤ w.till x + N.fin | _, _ => false
def mine (c : Chain N) (b : N.Blk) : World P := let d := b :: c; let up := weight w.best < weight d
  let w := ((w.ring .loss <| (accs E w).all fun k => (walk k.1 0 c b).all (lossOk w c b k)).ring .once <| (mined [b]).all fun x => (mined d).all fun y => onceOk w x y && onceOk w y x).ring .show <|
    (mined (if up then d else [b])).all (!w.dead.contains ·)
  let hs := w.hosts.map fun h => if weight d < weight w.best then h else if tipOf c != tipOf w.best then h.quit else let fast : Bool := h.passes < N.pace
      let sp := (h.accs E w).flatMap fun k => spentIn k.1 0 c b
      { h.arms fun a => if N.row c.length != N.row d.length || sp.any fun x => h.ln.know.all (fun y => y.2 != x || y.1 == a.id || h.ln.stop.contains y.1) ||
          (w.first x).any fun u => (a.tx.bind w.first).any fun v => (P.ins u.1.q).any (P.ins v.1.q).contains then { a with owe := none } else { a with t0 := a.t0 + fast.toNat }
        with fair := if fast || !h.able E w then h.fair else min (h.fair + 1) (need P d.length), passes := 0 }
  { w with chains := w.chains ++ [d], best := if up then d else w.best, hosts := hs }
def heardOk (hs : List N.Hdr) (pf : List N.Pf) : Bool := (hs.all fun x => w.chains.any (·.head?.any (N.hdr · == x))) && pf.all (N.holds w.chains)
/-- one fair pass, due every 7 s: server 0, the devices that are on (slow: no payment press yet), the user looks. Delegates and services are silent. -/
def pass (i : Nat) (h : Host P) (slow : Bool) (co : N.I) : World P :=
  let w := if w.now ≤ h.beat + 7 then w else w.at i fun h => { h.arms fun a => { a with t0 := w.best.length, owe := a.owe.filter fun _ => w.now ≤ h.beat + N.gap } with passes := 0 }; let nw := P.news w.best
  let net (w : World P) (y : List N.Hdr × List N.Pf × P.Msg) := if heardOk w y.1 y.2.1 then feed E i co w (.net 0 y.1 y.2.1 y.2.2) else w
  let w := (h.gets.map (P.serve w.best)).foldl net (net (w.at i ({ · with gets := [] })) (nw.1, [], nw.2))
  let w := w.recs.zipIdx.foldl (fun w (r, k) => if r.h != i || r.lie || r.back || !h.on.contains r.m || r.who.isNone then w else
    if slow && r.pay.isSome then w.at i (·.arms fun a => if a.id == r.id then { a with t0 := w.best.length } else a) else
    let w := answer E w k co false; feed E i co { w with recs := w.recs.modify k ({ · with back := true }) } (.rep r.m r.q (w.recs[k]?.bind (·.ans.join)))) w
  let w := feed E i co w .look
  let w := if w.hosts[i]?.any (fun h => Host.fresh w { h with ok := none } w.best && h.shown.any (·.2.1 == w.now)) then w else feed E i co w .stale
  ([.look, .tick].foldl (feed E i co) w).at i fun h => if w.now < h.beat + 7 then h else { h with passes := h.passes + 1, beat := w.now }
def liveOk (h : Host P) : Bool := let l := w.best.length
  (!h.able E w || h.fair < need P l || h.passes < N.pace || l ≤ h.born ||
    h.shown.any (fun s => s.1 == P.tip h.st && h.beat ≤ s.2.1) && (w.chain (P.tip h.st)).any (weight · == weight w.best) && h.grp.all fun g => (w.vault.lookup (h.own, g)).isSome ||
      (h.g E).any fun G => (h.on.eraseDups.filterMap (h.who E)).length < G.mem.length) &&
  h.armed.all fun a => a.owe.all fun e => !h.able E w || e < l + N.life / 5 || l ≤ a.t0 + if a.top = 0 then P.bound.1 else 2 * P.bound.1 / 3
end LedgerRules.HushGames
