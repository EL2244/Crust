import WalletProgram.Env
/-! The one wallet program: boot, step, disk. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore
variable {E : Env}
abbrev R (E : Env) := State E × List (Out E)
def R.then (r : R E) (f : State E → R E) : R E := let x := f r.1; (x.1, r.2 ++ x.2)
def each {α} (l : List α) (s : State E) (f : α → State E → R E) : R E := l.foldl (fun r a => r.then (f a)) (s, [])
def toAll (f : Nat → Out E) : List (Out E) := (List.range E.n).map f
def start (load : E.K → Option (Disk E)) (file : Option E.Ro) : R E :=
  ({ load, en := .start file, x := E.x0, synced := !E.stream }, if E.n = 1 then [.ones] else file.toList.flatMap fun r => toAll (.enrol · r))
def State.disk (s : State E) : Option (E.K × Disk E) := s.core.map fun k => (k.k, k.v, s.pend, s.top)
def State.upd (s : State E) (q : E.Q) : State E := { s with pend := s.pend.map fun x => if x.rid = q.rid then q else x }
def State.file (s : State E) (i : E.I) : Option E.Q := s.pend.find? (·.rid = i)
def State.sync (s : State E) (k : St E.sys) : Out E := .sync s.srv (if k.time = 0 ∧ !E.stream then k.v.ids.extract 0 ((k.v.ids.size / 64 - 1) * 64) else k.v.ids)
def hdOf (h : E.Hx) : Hd E.sys := let x := E.hd h; ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
def prev (k : St E.sys) (q : E.Q) : Option (Nat × Bool) := q.last.map fun x => (x.2.1, k.v.ids[x.2.1 - 1]? = some x.2.2)
def signed (k : St E.sys) (q : E.Q) : Bool := E.need k.k q.plan ≤ q.sigs.length
def able (k : St E.sys) (q : E.Q) : Bool := E.may q.plan q.first k.v.chain.length (E.aim k.v.chain.length q.plan (prev k q))
/-- a file of an act that is lapsed, refused or dropped, and not paid: it locks nothing, the next plan meets it -/
def loose (s : State E) (k : St E.sys) (q : E.Q) : Bool := s.pend.all fun y => y.aid ≠ q.aid || k.v.lapsed y || (y.stop || y.nay && s.pend.all fun z => z.aid ≠ q.aid || z.sigs.isEmpty) && !k.v.void y
/-- the duty: a file that is not in work, of an unpaid act, in its account -/
def owed (s : State E) (k : St E.sys) (x : E.Act) (q : E.Q) : Bool := (!(k.v.due q && !q.stop && !q.nay && (k.armed.lookup (E.sys.rid q)).isSome && (signed k q && able k q)) || E.kin q.plan x && s.pend.all (·.aid ≠ E.aid x)) &&
  s.pend.all (fun y => y.aid ≠ q.aid || !k.v.mined.any (·.1 = E.txid y.plan)) && (E.acct q.plan = E.src x || E.kin q.plan x)
def doubt (s : State E) (k : St E.sys) (x : E.Act) : List E.I := E.aid x :: k.v.tip :: (s.pend.filter fun q => q.aid = E.aid x || owed s k x q).map (·.rid)
variable (c : Ctx E)
def clk (s : State E) : Nat := clock (c.now / 1000) s.ok
def coin (k : St E.sys) (t : String) (l : List E.I) : E.I := E.hash t (E.saltOf k.k c.co :: l)
def pace (t : String) (n : Nat) : Nat := E.num (E.hash t (.replicate (n + 1) c.co))      -- no key
/-- the core, if it may show, plan or release -/
def State.on (s : State E) : Option (St E.sys) := s.core.filter fun k => k.fresh (clk c s) && s.synced && E.known (k.v.chain.length + 1)
def bal (s : State E) : R E := (s, [.bal ((s.core.map (·.v.chain.length)).getD 0) ((s.on c).map (·.v)) s.pend])
def arm (s : State E) (j : E.I) (h : Held E) (w : E.Wi) : R E := let u := E.due h.t0 c.now h.z
  ({ s with held := (j, { h with w := (w, u) }) :: s.held.filter (·.1 ≠ j) }, [.timer u])
/-- a form for file q at this fee: the old bytes if they are that form, else a proof -/
def form (s : State E) (q : E.Q) (fee : Nat) (new := true) : R E := match s.on c with
  | none => (s, []) | some k => let l := k.v.chain.length; let a := E.aim l q.plan (prev k q); let s := s.upd { q with sent := if q.last.isSome then q.sent else l, deleg := false }
    let g := { q with sent := l, deleg := false, fee := if fee = 0 then E.fee0 c.a k.k k.v.chain q.plan a else fee }
    match (k.made (clk c s) c.a g a c.co).filter fun _ => signed k q && !q.stop && E.leave l q.plan (prev k q) a with
    | none => (s, [.note "no-form"])
    | some (m, k) => let j := coin c k "job" [q.rid, k.v.tip]; let s := { s with core := k, held := s.held.filter (·.2.q.rid ≠ q.rid) }; let h : Held E := ⟨g, m, c.arr, q.deleg, pace c "timer" s.held.length, none⟩
      match q.last.filter (E.is ·.1 m.w) with
      | some w => arm c s j h w.1
      | none => ({ s with held := (j, if new then { h with t0 := min (c.arr + E.gap / 3) ((s.held.map fun y => y.2.w.elim (E.due y.2.t0 0 y.2.z) (·.2)).foldl max c.arr) } else h) :: s.held }, [if q.deleg then .job j (E.job c.a m.w q.plan j) else .make j g a m.w none (s.rds.lookup q.rid)])
/-- ask members that have not been asked, as many as are missing -/
def poll (s : State E) (q : E.Q) : R E := match (s.on c).filter fun k => k.attended (clk c s) (E.sys.rid q) && k.v.due q && !q.stop with
  | none => (s, []) | some k => let rd := match s.rds.lookup q.rid with | some r => r | none => E.round c.a k.k q.plan (coin c k "round" [q.rid])
    let l := (s.cards.filter fun x => E.cdAcct x.2 = E.acct q.plan && !s.tried.contains (q.rid, x.1) && (q.sigs.lookup (E.place x.2)).isNone && (E.quorum q.plan).all (·.contains (E.place x.2)))
    let l := (l.rotateLeft (E.num (coin c k "who" [q.rid]))).take (if s.tried.any (·.1 = q.rid) then l.length else E.need k.k q.plan - q.sigs.length); let t := l.map fun x => (q.rid, x.1)
    ({ s.upd { q with sent := if q.last.isSome then q.sent else k.v.chain.length } with asked := t ++ s.asked, tried := t ++ s.tried, rds := (q.rid, rd) :: s.rds },
      if l.isEmpty then [.ask .press q.rid] else l.zipIdx.map fun x => .press x.1.1 q.rid (E.req c.a k.k q.plan rd x.1.2) (x.2 = 0))
/-- a refused or dropped file is stopped; it stays until keep lets it go -/
def quit (s : State E) (q : E.Q) : State E := { s.upd { q with stop := true } with asked := s.asked.filter (·.1 ≠ q.rid), held := s.held.filter (·.2.q.rid ≠ q.rid) }
def askOf (s : State E) (k : St E.sys) (x : E.Act) : Ask E.sys := let l := k.v.chain.length; let ky := E.key x l ((k.v.held.filter fun e => E.ok x l e.x e.born && s.pend.all fun q => q.aid = E.aid x || loose s k q || k.v.void q || !meets 0 [e] q).map fun e => (e.x, e.born)); let u : Bool := s.sureOf = doubt s k x && s.sure ≠ 0 && s.sure ≤ c.now && c.now ≤ s.sure + 600000
  ⟨E.again x || !u && s.pend.any (fun q => q.aid = E.aid x && !k.v.void q), u, fun e => E.ok x l e.x e.born && (s.pend.all fun q => q.aid = E.aid x || loose s k q || k.v.void q || !meets 0 [e] q),
    fun e => if !u && s.pend.any fun q => meets 0 [e] q && owed s k x q then 0 else 1 + (ky (e.x, e.born)).getD (E.num (coin c k "pick" [E.nid e.x])), fun y => E.fits x l (y.map fun e => (e.x, e.born)) && y.head?.all fun e => !E.parked c.a k.k k.v.chain e.x e.born, E.count x, 0⟩
def pay (s : State E) (k : St E.sys) (x : E.Act) : R E := let t := clk c s; let rd := fun (e : Ent E.sys) => E.ready c.a k.k k.v.chain e.x e.born
  let a := askOf c s k x; let p := s.pend.filter fun q => q.aid = E.aid x || if k.v.void q then owed s k x q && !a.sure else !loose s k q      -- a retry meets every kept file of its act; loose files of other acts are met too, or put to the user
  let ask : R E := ({ s with sure := 0, sureOf := doubt s k x }, [.ask .doubt (E.aid x)])
  match (k.pick t p a rd).filter fun l => a.sure || s.pend.all fun q => q.aid ≠ E.aid x && !owed s k x q || meets 0 l q with
  | none => if (k.pick t p { a with sure := true } rd).isSome then ask else ({ s with sure := 0 }, [.note "pay-waits-rows"])
  | some l => let ins := l.map (·.x)
    match (k.build t c.a (x, ins, s.cards.map (E.place ·.2)) c.co).filter fun q => (s.file q.rid).isNone && s.pend.all (E.txid ·.plan ≠ E.txid q.plan) with
    | none => if !a.sure && s.pend.any fun q => q.aid ≠ E.aid x && owed s k x q then ask else ({ s with sure := 0 }, [.note "plan-fail"])
    | some q => let r := R.then ({ s with core := k.act (E.sys.rid q), pend := s.pend.map (fun y => { y with stop := y.stop || y.aid = q.aid || meets 0 l y }) ++ [q], once := q.rid :: s.once, sureOf := [] }, [.save, .planned x ins c.co q]) (poll c · q)
      if r.2.any (· matches .press ..) then r else ({ s with sure := 0 }, [.note "plan-fail"])
def try' (k : St E.sys) (q : E.Q) : Try := let l := k.v.chain.length
  if q.sent < l ∧ (prev k q).any (!·.2) then .resend else E.retry q.plan q.fee [((k.v.chain.take (l - q.sent)).map E.units).foldl max 0] l q.sent (E.aim l q.plan (prev k q))
/-- the fee for file q: x before a release; after one (sent is then the chain's length), the bump of try' if it needs no redo, else q's fee -/
def want (k : St E.sys) (q : E.Q) (x : Nat) : Nat := if q.last.isNone then x else match try' k q with | .bump y => if (E.redo q.plan y).isNone then y else q.fee | _ => q.fee
def care (q : E.Q) (s : State E) : R E := match (s.on c).filter fun k => k.v.due q && !q.stop && !q.nay && s.held.all fun h => h.2.q.rid ≠ q.rid || h.2.out && h.2.w.isNone with
  | none => (s, []) | some k => let l := k.v.chain.length
    match if q.last.isNone && signed k q && k.attended (clk c s) (E.sys.rid q) && s.held.all (·.2.q.rid ≠ q.rid) then Try.resend else try' k q, k.attended (clk c s) (E.sys.rid q), signed k q with
    | .wait, _, _ | .stop, _, _ => (s, [])
    | _, false, _ => if q.last.isNone then (s.upd { q with sent := l }, [.ask .plan q.rid]) else (s, if (l - q.sent) % 4 = 0 then [.ask .plan q.rid] else [])
    | _, _, false => if q.sent + E.wait ≤ l then poll c s q else (s, [])
    | .resend, _, _ => form c s q q.fee
    | .bump y, _, _ => if (E.redo q.plan y).isNone then form c s q (if q.last.isSome then y else q.fee) else let r := q.rid
      R.then ({ s with told := r :: s.told }, if s.told.contains r then [] else [.ask .redo r]) (form c · q q.fee)
/-- the one place where forms leave: the sender holds the bytes to the time named, and drops them if it is past -/
def fire (h : E.I × Held E) (s : State E) : R E := match s.on c, h.2.w, s.file h.2.q.rid with
  | some k, some (w, u), some q => if c.arr < u then (s, []) else if u + E.slack < c.now then arm c s h.1 { h.2 with z := pace c "late" s.held.length } w else
    let s := { s with held := s.held.filter (·.1 ≠ h.1) }; let a := h.2.m.an
    if !q.stop && h.2.q.fee = want k q h.2.q.fee && k.leave (clk c s) q h.2.m && E.leave k.v.chain.length q.plan (prev k q) a then let nd := E.via q.node (pace c "via" s.held.length)
      (s.upd { q with fee := h.2.q.fee, first := q.first <|> some a, last := (w, a, k.v.ids.getD (a - 1) E.gen), node := nd, sent := k.v.chain.length }, [.save, .pack nd w q (u + 2 * E.slack)])
    else form c s q (want k q h.2.q.fee) false
  | _, _, _ => (s, [])
def side (s : State E) (m : Option (String × ByteArray)) : R E := match s.core with
  | none => (s, []) | some k => let y := E.side c.a k.k s.x (s.on c).isSome k.v.chain (k.v.box.map fun e => (e.x, e.born, e.dead)) m (coin c k "side" []); ({ s with x := y.1 }, (y.2.filter fun z => z.1 = "" || (s.on c).isSome).map fun z => .aux z.1 z.2)
/-- the files of an act go together -/
def tend (s : State E) (k : St E.sys) : R E := let p := s.pend.filter fun q => s.pend.any fun y => y.aid = q.aid && k.v.keep E.fin y; let u (i : E.I) := p.any (·.rid = i)
  let s := { s with core := k, pend := p, held := s.held.filter (u ·.2.q.rid), asked := s.asked.filter (u ·.1), tried := s.tried.filter (u ·.1), rds := s.rds.filter (u ·.1) }
  (((side c s none).then fun s => each s.held s (fire c)).then fun s => each s.pend s (care c)).then (bal c)
def shut (q : E.Q) : E.Q := if E.rounds q.plan && q.kept.isEmpty then { q with sigs := [], deleg := false } else { q with deleg := false }
def keys (s : State E) (k : E.K) : R E := if s.core.isSome then (s, []) else
  let d := s.load k; let b := boot (S := E.sys) k (d.map (·.1)); ({ s with core := b, load := fun _ => none, top := if E.stream then max b.v.ids.size ((d.map (·.2.2)).getD 0) else 0, pend := ((d.map (·.2.1)).getD []).map shut }, [s.sync b])
def go (s : State E) (k : St E.sys) (q : E.Q) : R E := let q := { q with stop := false, nay := false }; let s := { State.upd { s with pend := s.pend.map fun y => { y with stop := y.stop || y.aid = q.aid } } q with core := k.act (E.sys.rid q), tried := s.tried.filter (·.1 ≠ q.rid), once := s.once.filter (· ≠ q.rid) }
  if signed k q then form c s q q.fee else poll c s q
def user (s : State E) : User E → R E
  | .found => if E.n = 1 then (s, if s.core.isNone then [.ones] else []) else match s.en.ros with      -- enrol, or call the members whose card is missing
    | some r => (s, ((List.range E.n).filter fun m => !s.en.seen.contains (toString m)).map (.enrol · r)) | none => ({ s with found := true, parts := [] }, toAll .leaf)
  | .rescan => if E.stream then ({ s with core := s.core.map (boot ·.k none), held := [], synced := false }, [.save, .sync s.srv #[]]) else (s, [])      -- the engine starts again at the birthday
  | .opt b => side c s ("", b)      -- opt in to a service
  | .look => bal c s | .server v => ({ s with srv := v }, []) | .lost m => ({ s with cards := s.cards.filter (·.1 ≠ m) }, [])
  | .drop i => (((s.file i).map (quit s)).getD s, [])
  | u => match s.on c, s.core.filter fun k => k.time ≠ 0 && s.synced with
    | none, none => (s, [.note "no-tip"])
    | none, some k => let o := k.v.tip
      if !E.known (k.v.chain.length + 1) then (s, [.ask .update o]) else if (match u with | .go .oldTip i => decide (i = o) | _ => false) then (each s.pend { s with ok := c.now / 1000 } (care c)).then (bal c) else (s, [.ask .oldTip o])
    | some k, _ => match u with
      | .pay x => (s.pend.reverse.find? fun q => q.aid = E.aid x && (k.v.due q && (E.eqv q.plan x && able k q)) && !(q.stop && !signed k q && (E.quorum q.plan).isSome)).elim
          (pay c s k ((s.pend.find? fun q => q.aid = E.aid x && (E.ins q.plan).all k.v.has).elim x (E.same ·.plan x))) (go c s k)
      | .issue x => (s, (E.addr k.k k.v.chain.length k.v.tip x c.co).toList.flatMap fun a => (s.cards.filter fun d => d.1 = E.me && E.cdAcct d.2 = a.1).map fun d => .shw d.1 d.2 a.2)      -- on her own device
      | .go .doubt i => (if s.sureOf.head? = some i then { s with sure := c.now } else s, [])
      | .go .redo i => (((s.file i).filter fun q => s.told.contains i && k.v.due q && !q.stop).bind fun q => E.redo q.plan (2 * q.fee)).elim (s, []) (pay c s k)
      | .go .plan i | .go .press i => (s.file i).elim (s, []) (go c s k)
      | _ => (s, [])
def got (s : State E) (b : Bool) : Option (List E.Pt) := (List.range E.n).mapM fun m => s.parts.lookup (m, b)
def act (s : State E) : In E → R E
  | .user u => user c s u
  | .part m b x => if !s.found ∨ E.n ≤ m ∨ s.en.ros.isSome ∨ (s.parts.lookup (m, b)).isSome then (s, [.note "member-unasked"]) else let s := { s with parts := ((m, b), x) :: s.parts }
    match (got s false).bind E.ros1, got s true with
    | some r, some l => let r := E.ros2 r l; ({ s with en := s.en.offer r }, toAll (.enrol · r))
    | some r, none => (s, if b then [] else toAll (.share · r)) | _, _ => (s, [])
  | .card m d => if E.n ≤ m then (s, []) else if E.n = 1 then
      if s.core.isSome ∨ E.accts ≤ E.cdAcct d ∨ s.cards.any (E.cdAcct ·.2 = E.cdAcct d) then (s, []) else let s := { s with cards := (m, d) :: s.cards }
      ((E.keys1 (s.cards.map (·.2))).filter fun _ => s.cards.length = E.accts).elim (s, []) (keys s)
    else match s.en.card E.n E.t (toString m) (E.fit · d) with
      | none => (s, [.note "card-off-roster"])
      | some (en, o) => R.then ({ s with en, cards := (m, d) :: s.cards }, o.toList.map fun r => .roster r) fun s => o.elim (s, []) (keys s <| E.keysR ·)
  | .pressed m i g => match s.core, s.file i with
    | some k, some q => if signed k q then (s, []) else let op := s.asked.contains (i, m); let rd := if E.rounds q.plan then s.rds.lookup i else some (E.round c.a k.k q.plan c.co); let s := { s with asked := s.asked.filter (· ≠ (i, m)) }
      match (s.cards.find? fun x => x.1 = m && E.cdAcct x.2 = E.acct q.plan).bind fun d => (g.filter fun y => rd.any (E.good c.a k.k q.plan · d.2 y) && (q.sigs.lookup (E.place d.2)).isNone).map (E.place d.2, ·) with
      | some y => let q := { q with sigs := y :: q.sigs, nay := false }; R.then (s.upd q, [.save]) fun s => if signed k q then form c s q q.fee else (s, [])
      | none => if E.n = 1 ∧ g.isNone then (s.upd { q with nay := q.nay || s.once.contains i }, [.note "refused"]) else if !op then (s, [.note "member-unasked"]) else if s.asked.any (·.1 = i) then (s, []) else poll c s q
    | _, _ => (s, [])
  | .tip w => if E.stream ∨ w ≠ s.srv then (s, []) else (bal c s).then fun s => (s, s.core.toList.map s.sync)
  | .blocks f bs top => match (s.core.filter fun k => !E.stream && f ≤ k.v.ids.size && !bs.isEmpty && k.v.ids.size < f + bs.length + (decide (k.time = 0)).toNat && bs.all (E.work c.a ·.1)).bind
      (·.adopt f (bs.map fun x => (hdOf x.1, E.read x.1 x.2)) (c.now / 1000)) with
    | none => (s, [.note "host-bad-advice"]) | some k => R.then (s, .save :: if k.v.ids.size < top then [s.sync k] else []) (tend c · k)
  | .feed f h b last => match (s.core.filter fun _ => E.stream && E.work c.a h).bind fun k => (E.read h b (k.v.cut f).chain).bind (k.feed (E.thin k.k) f (hdOf h) · (if k.time ≠ 0 ∧ (k.v.cut f).ids.size < s.top then k.got else c.now / 1000)) with
    | none => ({ s with synced := false }, [.note "feed-refused"]) | some k => (tend c { s with synced := last && s.top ≤ k.v.ids.size, top := max s.top k.v.ids.size } k).then (·, [.save])
  | .proved j b => match (s.held.lookup j).filter fun h => h.out && h.w.isNone with
    | some h => ({ s with held := (j, { h with out := false }) :: s.held.filter (·.1 ≠ j) }, [.make j h.q h.m.an h.m.w b (s.rds.lookup h.q.rid)]) | none => (s, [])
  | .made j w kept => match (s.held.lookup j).filter (·.w.isNone) with
    | some h => let s := ((s.file h.q.rid).map fun q => s.upd { q with kept }).getD s
      (w.filter (E.is · h.m.w)).elim ({ s with held := s.held.filter (·.1 ≠ j) }, [.note "bad-proof"]) (arm c s j h)
    | _ => (s, [])
  | .aux who b => if who = "" then (s, []) else side c s (who, b)
  | .wake => each s.held s (fire c)
/-- a sleep disarms; a clock set back is a load of the own View -/
def step (s : State E) (i : In E) : R E := (act c (if c.now < s.seen ∨ s.seen + E.gap < c.now then
  { s with core := s.core.map fun k => if c.now < s.seen then boot k.k k.v else k.sleep, pend := s.pend.map shut, held := [], rds := [], asked := [], beat := 0, ok := 0, sureOf := [], seen := c.now } else { s with seen := c.now }) i).then fun s =>
  if c.now < s.beat then (s, []) else ({ s with beat := c.now + E.gap / 2 }, [.timer (c.now + E.gap / 2)])
end LedgerRules.ConsentProgram
