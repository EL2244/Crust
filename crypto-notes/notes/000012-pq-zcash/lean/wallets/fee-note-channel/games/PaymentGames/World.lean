import PaymentGames.FreeTerms
/-! The environment: a block tree, servers, devices, users, and the adversary's moves. Wallet 0 is the adversary A. -/
namespace Pay
abbrev T := Term

/-- Outcomes: avg = chance (an honest small coin), max = the adversary's choice. -/
inductive Tr (α : Type) where
  | leaf (a : α) | avg (l : List (Tr α)) | max (l : List (Tr α))
instance : Inhabited (Tr α) := ⟨.max []⟩
partial def Tr.bind : Tr α → (α → Tr β) → Tr β
  | .leaf a, f => f a | .avg l, f => .avg (l.map (·.bind f)) | .max l, f => .max (l.map (·.bind f))
instance : Monad Tr where
  pure := .leaf
  bind := Tr.bind
partial def Tr.flat : Tr α → Float → List (Float × α)
  | .leaf a, p => [(p, a)]
  | .avg l, p | .max l, p => l.flatMap (·.flat (p / l.length.toFloat))

/-- How the servers treat one session. -/
structure Srv where
  tip : Option Nat := none       -- the block shown as tip: stale, forked or fake
  drop : List Nat := []          -- versions left out of the tables
  add : List Nat := []           -- versions shown in the tip block
  only : Option String := none   -- drop and add touch tables of this name only ("#coins": the list of own coins)
  regDown : Bool := false
  deep : Bool := false           -- the user's request, not the server's
  cold : Bool := false           -- the user's: Send and the press now, Prove at a later move
  fast : Nat := 1                -- the host's clock is off by fast - 1 blocks (0, 1, 2)
  unfiled : Bool := false        -- tables are built by P.loose
  junk : Bool := false           -- a junk row is served, if A can derive the key now
  failAt : Option Nat := none    -- reads fail from this round on
  spoil : Option T := none       -- the place of this key is spoilt; any word on a tape or public at the END of the trace
  spoils : List T := []          -- with spoil: any set of places
  reg : Option T := none         -- the registry answers this word
  deriving Inhabited
inductive Role | chain | pool | reads | reg | svc | link | adv
  deriving BEq, Repr, Hashable, Inhabited
/-- One query as the cost function needs it: kind 0 get, 1 all, 2 clr, 3 dig, 4 put. -/
structure Q where
  db : Db
  kind : Nat
  rows : Nat
  bytes : Nat
  bits : Nat                     -- size of the true answer
  deriving Inhabited
structure Snap (S : Type) where
  w : Nat
  st : S
  last : Record T
  lied : Option Nat              -- number of blocks made before the last unseen lie in its history
  intact : Bool                  -- every earlier call of the wallet is in its history, no lie
  used : Bool := false
  t : Nat := 0
  tip : Nat := 0                 -- the block of its last view
  anc : List Nat := []           -- the calls in its history, by number of the state saved
  lt : Nat := 0                  -- the call of the last unseen lie
structure AddrI where
  w : Nat
  a : Addr T
  asker : Nat
  held : Bool
  host : Bool                    -- made by an honest host (else: passed the device)
  ht : Nat := 0
  t : Nat := 0
  deriving Inhabited
structure Appr where
  w : Nat
  d : Draft T
  disp : List (T × Nat)
  host : Bool
  to : List (Nat × Nat × Nat)    -- address, value, text
  job : Bool := false            -- A holds the openings
  intact : Bool := false
  asked : List T := []           -- cm of the requested inputs
  deriving Inhabited
structure Ver where
  ap : Nat
  u : Uns
  ab : Nat
  x : PTx T
  raw : Bool
  anc : List Nat := []           -- its call, then the calls known to the copy that proved it (since its last lie)
  deriving Inhabited
structure Blk where
  ids : List Nat                 -- ancestors and itself, oldest first
  bs : List (Block T)
  vs : List (Nat × Nat)          -- (version, height) on this branch
  ok : Bool
  sp : List (T × T × Nat × Nat) := []            -- spends on this branch: cm, mk, signer, height
  deriving Inhabited
structure Cfg where
  E : Nat := 2
  ram : Bool := false            -- ram: a state is used once whole, later through boot
  flip : Bool := false           -- the wire order of actions is reversed
  birth : Nat := 0
  calm : Bool := false           -- search only: no Drop, no Reorg
  deriving Inhabited
/-- Advice: none = Restore; some 0 = the wallet's newest state; some k = k states back (Clone, Rollback);
    some (1000 + t) = its newest state at time t. An input 1000 + a (own output) or 2000 + a (receipt) names the largest live note made by approval a;
    999 the largest live note, 998 the largest that no approval spends. -/
abbrev Adv := Option Nat
inductive Move where
  | issue (w : Nat) (k : Adv) (asker : Nat) (ka : Adv := some 0) (s : Srv := {})
  | pay (w : Nat) (k : Adv) (to : List (Nat × Nat × Nat)) (ins : List Nat) (vin : Nat := 0) (s : Srv := {})
  | build (w : Nat) (k : Adv) (to : List (Nat × Nat × Nat)) (ins : List Nat)   -- never pressed
  | prove (k : Adv) (ap : Nat) (fee : Nat := 1) (s : Srv := {})
  | sync (w : Nat) (k : Adv) (s : Srv := {})
  | mine (vs : List Nat) (back : Nat := 0)       -- on the ancestor back blocks below the tip (1000: on the tip, then lag empty blocks); all else is Drop
  | onto (b : Nat)                               -- a valid block of the tree becomes the tip
  | fake (vs : List Nat)                         -- an invalid block on the tip, for views only
  | idle (n : Nat)
  | alien (w : Nat) (i : Nat)                     -- a spend under the seed with a foreign memo
  | give (a : Nat) | reveal (w : Nat) (l : Level) | corrupt (w : Nat) | detach (w : Nat) | job (ap : Nat)
  | file (f : Eff T) (u : Uns) | press (w : Nat) (f : Eff T) (ev : T) | raw (ap : Nat) (u : Uns) (b : Option Nat := none)
  | forge (x : PTx T)                            -- an unminable transaction, for lies and fake blocks
  | addr (str fp : T) (to : Nat) | askAs (w : Nat) (k : Adv) (m : T) | fetch (q : Query T) (s : Srv := {})
  | sim (w : Nat) (k : Adv) (own : Bool) (to : List (Nat × Nat × Nat)) (ins : List Nat) (vin : Nat := 0) (s : Srv := {})   -- A runs Sync, Send
  | shown (w : Nat) (str ev : T) | xport (w : Nat) (r : T) | put (k v : T)
  | note (n : Nat) | ack (a : Nat) | tell (ap : Nat) | wipe
  | replay (t : Nat)                             -- extra: the next call reuses the coins of step t (Snap, Replay)
  deriving Inhabited

structure World (P : Proto T) where
  cfg : Cfg
  t : Nat := 0
  blks : Array Blk
  tip : Nat := 0
  snaps : Array (Snap P.St) := #[]
  addrs : Array AddrI := #[]
  apprs : Array Appr := #[]
  vers : Array Ver := #[]
  reg : List (T × T) := []
  rho : List (Nat × T × Nat) := []
  fr : Array (Role × T) := #[]
  seen : Array (Nat × T) := #[]
  att : List Nat := []
  again : Option Nat := none
  acked : List (Nat × T × T) := []               -- wallet, cm, block hash: credited once under true servers
  hostile : Bool := false                        -- a hostile host or prover of an honest wallet has acted
  flags : List String := []
  sess : Array (String × Nat × List (List Q)) := #[]
  res : Option String := none                    -- why the last move did nothing
  okSync : List Nat := []
  drafts : List (Nat × List Nat × List T × Nat × Option Nat) := []      -- of honest Sends: wallet, addresses, inputs, height, approval
  det : Bool := false
  now : Nat := 0                                 -- greatest height reached
  sims : List (Draft T × Uns) := []
  kc : Know := {}                                -- A's knowledge after the first kn frames
  kn : Nat := 0
  burnt : List Nat := []                         -- wallets whose host key A once held
  moves : List Move := []                        -- newest first

def seed (w : Nat) : T := if w == 0 then .atom "adv" 0 else .atom "seed" w
def txt (t : Nat) : T := fix 32 (num t)
variable {P : Proto T}
def World.init (P : Proto T) (c : Cfg := {}) : World P :=
  { cfg := c, blks := #[⟨[0], [⟨0, .atom "blk" 0, []⟩], [], true, []⟩] }
def World.top (w : World P) : Blk := w.blks[w.tip]!
def World.ht (w : World P) : Nat := w.top.bs.length - 1
def World.view (w : World P) (b : Nat) (p : Nat := 0) (s : Srv := {}) : View T :=
  ⟨w.cfg.E, (w.blks[b]!.bs.map (·.hash)).toArray, w.cfg.birth, s.deep, w.now + s.fast - 1,
    let l := w.blks[b]!.bs.flatMap (·.txs); let gone := s.drop.map (w.vers[·]!.x.id)      -- the lane lies as the tables do
    (if P.tv || !s.only.all (· == "#coins") then l else l.filter (!gone.contains ·.id) ++ s.add.map (w.vers[·]!.x)).filterMap (·.ext.filter (ownCoin (seed p)))⟩
def World.frame (w : World P) (C : List Role) : List T :=
  (w.fr.toList.filter fun (r, _) => C.contains r).map (·.2)
def allRoles : List Role := [.chain, .pool, .reads, .reg, .svc, .adv]
def World.K (w : World P) : Know := if w.kn == w.fr.size then w.kc else
  ((World.frame { w with fr := w.fr.extract w.kn w.fr.size } allRoles).foldl Know.add w.kc).close true
def World.cacheK (w : World P) : World P := { w with kc := w.K, kn := w.fr.size }
def World.show (w : World P) (r : Role) (x : T) : World P := { w with fr := w.fr.push (r, x) }
def World.flag (w : World P) (s : String) : World P := if w.flags.contains s then w else { w with flags := s :: w.flags }
def mkCert (b x : T) : T := Term.app .cert [b, x]
def rowsOf (P : Proto T) (d : Db) (tb : List (T × T)) (k : T) : List T :=
  (((tb.filter (·.1 == k)).map (·.2)).filter (size · ≤ 8 * P.width d)).take (P.cap d)
def flipTx (P : Proto T) (c : Cfg) (x : PTx T) : PTx T :=
  if c.flip then { x with pairs := x.pairs.reverse } else x

structure RS where
  n : Nat := 0
  rho : List (Nat × T × Nat)
  reg : List (T × T)
  rounds : List (List Q) := []
  out : List (Role × T) := []
  seen : List T := []
  lied : Bool := false
  devs : Nat := 0
  det : Bool := false            -- a small value was drawn from keys alone
  tabs : List (Db × List (T × T) × List (T × T)) := []
structure Cx (P : Proto T) where
  wd : World P
  s : Srv
  kind : String                  -- "coin", or "adv" if A runs the code
  base : Nat
  device : Option T              -- seed of the attached device
  K : Thunk Know
def dbShow (d : Db) : T := tup [dbWord d, num d.top]
def answer (c : Cx P) (r : RS) (q : Query T) : Ans T × RS :=
  let w := c.wd; let E := w.cfg.E
  let B := w.blks[c.s.tip.getD w.tip]!
  let gone := c.s.drop.map (w.vers[·]!.x.id)
  let tp := B.bs.length - 1
  let fed := if c.s.drop.isEmpty && c.s.add.isEmpty then B.bs else B.bs.map fun b =>
    { b with txs := b.txs.filter (!gone.contains ·.id) ++ (if b.ht == tp then c.s.add.map (flipTx P w.cfg w.vers[·]!.x) else []) }
  let P' := if c.s.unfiled then { P with index := P.loose.getD P.index } else P
  let down := match c.s.failAt with | some n => n ≤ r.rounds.length | none => false
  let d0 : Db := match q with | .get d _ | .clr d _ | .all d | .dig d => d | .put .. => { name := "#reg" }
  let r := if d0.name == "#reg" || r.tabs.any (·.1 == d0) then r else
    let t0 := table P E d0 B.bs
    { r with tabs := (d0, t0, if (c.s.drop.isEmpty && c.s.add.isEmpty && !c.s.unfiled) || !c.s.only.all (· == d0.name) then t0 else table P' E d0 fed) :: r.tabs }
  let tabs := fun (d : Db) => if d.name == "#reg" then (r.reg, r.reg) else ((r.tabs.find? (·.1 == d)).map (·.2)).getD ([], [])
  let kept := fun (d : Db) => d.name == "#cm" || d.name == "#tx" || d.name == "#hdr"
  let com := fun (d : Db) => d.name == "#hist" && (d.arg.headD 0 + 1) * E + P.L ≤ d.top + 1
  let void := P.tv && d0.name != "#reg" && (!B.ok || c.s.spoil.isSome || (tabs d0).1 != (tabs d0).2)
  let log := fun (r : RS) (d : Db) (k rows bytes bits : Nat) =>
    { r with rounds := r.rounds.dropLast ++ [r.rounds.getLastD [] ++ [(⟨d, k, rows, bytes, bits⟩ : Q)]] }
  let role := fun (d : Db) => if d.name == "#reg" then Role.reg else Role.reads
  let keyed := fun (d : Db) (k : T) (kind : Nat) =>
    let (t0, t1) := tabs d
    let r := log r d kind t0.length (P.cap d * P.width d) ((rowsOf P d t0 k).map size).sum
    let r := { r with out := r.out ++ [(role d, tup [num w.t, dbShow d])] ++ (if kind != 0 then [(role d, k)] else []) }
    let a0 := rowsOf P d t0 k
    let hit := c.s.spoil == some k || (c.s.spoil.isSome && c.s.spoils.contains k)
    let a1 := if d.name == "#reg" && c.s.reg.isSome then c.s.reg.toList else if hit then (if c.s.junk && (know (w.frame [.chain, .pool, .adv])).forge k then [.atom "adv" 80] else []) else rowsOf P d t1 k
    let ce := some (mkCert (B.bs.getD d.top default).hash (fact d k a0))
    if (if d.name == "#reg" then c.s.regDown else down) || void || d.top > tp || (hit && com d) then (({ ok := false } : Ans T), r)
    else if com d then (if a0 == a1 then ({ rows := a0, cert := ce }, { r with lied := r.lied || !B.ok }) else ({ ok := false }, r))
    else ({ rows := a1, cert := if kept d && a0 == a1 && !a0.isEmpty then ce
        else if P.loc d && !a1.isEmpty && a1.all (fun x => t0.any (·.2 == x) || (c.s.unfiled && (table P' E d B.bs).any (·.2 == x))) then some (mkCert (B.bs.getD d.top default).hash (fact d nil0 a1)) else none }, { r with lied := r.lied || a0 != a1 || !B.ok })
  match q with
  | .get d k => keyed d k 0
  | .clr d k => keyed d k 2
  | .put k v => let r := log r { name := "#reg" } 4 1 ((size k + size v) / 8) 0
    ({ ok := !c.s.regDown }, { r with reg := if c.s.regDown then r.reg else r.reg ++ [(k, v)], out := r.out ++ [(Role.reg, tup [num w.t, k, v])] })
  | .all d | .dig d =>
    let (t0, t1) := tabs d
    let enc := fun (t : List (T × T)) => t.map fun (k, v) => tup [k, v]
    let whole := match q with | .all _ => true | _ => false
    let r := log r d (if whole then 1 else 3) t0.length (if whole then ((enc t1).map (size · / 8)).sum else 32)
      (if whole then (t0.map fun (k, v) => (if k == nil0 then 0 else size k) + if v == nil0 then 0 else size v).sum else 256)
    let r := { r with out := r.out ++ [(role d, tup [dbShow d, num (if whole then 1 else 3)])] }
    if down || void || d.top > tp || (com d && enc t0 != enc t1) then ({ ok := false }, r)
    else ({ rows := if whole then enc t1 else [H "dig" (enc t1)] }, { r with lied := r.lied || enc t0 != enc t1 || !B.ok })

def regQ : Query T → Bool | .put .. => true | .get d _ | .clr d _ | .all d | .dig d => d.name == "#reg"
partial def run (c : Cx P) {n : Bool} {α : Type} : Prog T n α → RS → Tr (Except String α × RS)
  | .ret a, r => .leaf (.ok a, r)
  | .stop s, r => .leaf (.error s, r)
  | .coin k, r => let x := Term.atom c.kind (c.base * 1000 + r.n)
    run c (k x) { r with n := r.n + 1, seen := if n then x :: r.seen else r.seen }
  | .small V x k, r =>
    match r.rho.find? (fun (V', x', _) => V == V' && x == x') with
    | some (_, _, i) => run c (k i) r
    | none =>
      let det := !(subterms x).any fun u => match u.f with | .atom "coin" n => n / 10000 == c.base / 10 | _ => false
      let l := (List.range V).map fun i => run c (k i) { r with rho := (V, x, i) :: r.rho, det := r.det || det }
      if c.kind == "adv" || (det && c.K.get.ded x) then .max l else .avg l
  | .ask _ qs k, r =>
    let (as, r) := qs.foldl (fun (as, r) q => let (a, r) := answer c r q; (as ++ [a], r))
      ([], { r with rounds := r.rounds ++ [[]], out := r.out ++ if qs.all regQ then [] else [(.reads, num r.rounds.length)] })
    run c (k as) { r with seen := as.flatMap (fun a => a.rows ++ a.cert.toList) ++ r.seen }
  | .dev _ q k, r => match c.device with
    | none => run c (k none) r
    | some sd => (run { c with kind := if sd == seed 0 then "adv" else "coin" } (P.xport sd q) r).bind fun (x, r) =>
        run c (k x.toOption) { r with devs := r.devs + 1, seen := x.toOption.toList ++ r.seen }

def World.snapIx (w : World P) (p : Nat) (k : Adv) : Option Nat :=
  k.bind fun k => let l := ((w.snaps.toList.zipIdx.filter fun (x, _) => x.w == p && (k < 1000 || x.t + 1000 ≤ k)).map (·.2)).reverse
    l[if k < 1000 then k else 0]?
def World.snap (w : World P) (p : Nat) (k : Adv) : Snap P.St :=
  match (w.snapIx p k).bind (w.snaps[·]?) with
  | some s => { s with intact := s.intact && w.snapIx p k == w.snapIx p (some 0), st := if w.cfg.ram && s.used then P.boot s.st else s.st }
  | none => ⟨p, P.nil, {}, none, (w.snapIx p (some 0)).isNone, false, 0, 0, [], 0⟩
/-- Run host code of wallet p. byA = true or p = 0: A runs it and sees all. -/
def World.call (w : World P) (name : String) (p : Nat) (s : Srv) (slot : Nat) (pr : Host T α) (byA : Bool := false) :
    Tr (Except String α × Bool × World P) :=
  let a := byA || p == 0
  let c : Cx P := ⟨w, s, if a then "adv" else "coin", (w.again.getD w.t) * 10 + slot + 1,
    if !byA || w.att.contains p then some (seed p) else none, Thunk.mk fun _ => w.K⟩
  (run c pr { rho := w.rho, reg := w.reg }).bind fun (x, r) =>
    let w := { w with rho := r.rho, reg := r.reg, det := w.det || (r.det && !a) }
    let w := if a then r.seen.foldl (·.show .adv ·) w else
      { w with fr := w.fr ++ (if r.out.all (·.1 != .reads) then #[] else #[(Role.reads, tup [num w.t, num (s.tip.getD w.tip)])]) ++ r.out.toArray
               seen := w.seen ++ (r.seen.map (p, ·)).toArray, sess := w.sess.push (name, p, r.rounds) }
    let w := if r.devs > 0 && !a then w.flag s!"note: {name} calls the device" else w
    .leaf (x, r.lied || (!(s.drop.isEmpty && s.add.isEmpty) && (w.view (s.tip.getD w.tip) p s).coins != (w.view (s.tip.getD w.tip) p).coins), w)
def World.devRun (w : World P) (slot : Nat) (pr : Dev T α) : Tr (Except String α × World P) :=
  let c : Cx P := ⟨w, {}, "coin", (w.again.getD w.t) * 10 + slot + 1, none, Thunk.mk fun _ => w.K⟩
  (run c pr { rho := w.rho, reg := w.reg }).bind fun (x, r) => .leaf (x, { w with rho := r.rho })
def World.save (w : World P) (k : Adv) (sn : Snap P.St) (st : P.St) (lied : Bool) (s : Srv) (last := sn.last) : World P :=
  let h := w.blks.size
  let sv := match w.snapIx sn.w k with | some i => w.snaps.modify i (fun x => { x with used := true }) | none => w.snaps
  { w with snaps := sv.push ⟨sn.w, st, last, if lied then some (max h (sn.lied.getD 0)) else sn.lied, sn.intact && !lied, false, w.t, s.tip.getD w.tip, w.snaps.size :: sn.anc, if lied then w.snaps.size else sn.lt⟩ }
def World.no (w : World P) (s : String) : Tr (World P) := .leaf { w with res := some s }
def Record.live (r : Record T) : List (Credit T) := r.got.filter fun c => c.note.v > 0 && !r.spent.contains c.note.cm
def owns (P : Proto T) (p : Nat) (o : Owner T) : Bool := o.hot.isNone && o.ak == vk (P.ask (seed p) o.path)
def signed (P : Proto T) (p : Nat) (f : Eff T) : Bool :=
  (f.au :: f.ins.map (·.own)).all fun o => owns P p o || (o.hot.map vk == some o.ak)
/-- certs under real or fake blocks of the tree that A may fetch are shown to A by running code; others need a fake header -/
def World.release (w : World P) (ap : Nat) (u : Uns) (b : Nat) (raw : Bool) (anc : List Nat := []) : World P :=
  let B := w.blks[b]!; let f := w.apprs[ap]!.d.eff
  if !provable P w.cfg.E B.bs f u then { w with res := some "not provable" } else
  let x := publish P w.cfg.E f u
  let born := fun (c : T) => ((B.bs.find? fun k => k.holds c).map (·.ht / w.cfg.E)).getD 0
  let w := if raw then w else w.show .svc (tup [num w.t, tup (((f.ins.map fun i => born i.note.cm).mergeSort (· ≤ ·)).map num)])
  { w with vers := w.vers.push ⟨ap, u, B.ids[u.anchor]!, x, raw, (w.snaps.size - 1) :: anc⟩ }.show .pool (tup [num w.t, x.toW, num B.ids[u.anchor]!])
def World.prove (w : World P) (k : Adv) (ap fee : Nat) (s : Srv) : Tr (World P) := do
  let a := w.apprs[ap]!; let sn := w.snap a.w k; let b := s.tip.getD w.tip
  let (x, lied, w) ← w.call "prove" a.w s 3 (P.prove (P.key .host (seed a.w)) (w.view b a.w s) a.d fee sn.st)
  match x with
  | .error e => w.no s!"prove: {e}"
  | .ok (u, st) => if !provable P w.cfg.E w.blks[b]!.bs a.d.eff { u with fee := fee } then w.no "not provable" else
    pure ((w.save k sn st lied s).release ap { u with fee := fee } b false (if lied then [] else sn.anc.filter (· ≥ sn.lt)))
def World.req (w : World P) (sn : Snap P.St) (to : List (Nat × Nat × Nat)) (ins : List Nat) (vin : Nat) : Option (Req T) := do
  let cs ← ins.mapM fun i => if i < 998 then sn.last.live[i]? else if i < 1000 then
    ((sn.last.live.filter fun c => i == 999 || w.apprs.all fun a => a.d.eff.ins.all (·.note != c.note)).mergeSort (·.note.v ≥ ·.note.v)).head? else
    let g := (w.vers.toList.filter (·.ap == i % 1000)).flatMap (·.x.words)
    ((sn.last.live.filter (g.contains ·.note.cm)).mergeSort (·.note.v ≥ ·.note.v)).head?
  let to' ← to.mapM fun (a, v, t) => (w.addrs[a]?).map fun x => (x.a.str, v, txt t)
  if (cs.map (·.note.v)).sum + vin < (to.map (·.2.1)).sum + 2 then none else
  pure { to := to', ins := cs, ext := if vin > 0 then some (mkCoin (seed (sn.w % 100)) (.atom "ext" w.t)) else none, vin, cap := 2, last := sn.last }
def dateOk (w : World P) (d : Display T) : Bool :=
  match d.date with | none => true | some e => let n := w.ht / w.cfg.E; e ≤ n + 1 && n ≤ e + 1
def perm [BEq α] (a b : List α) : Bool := a.length == b.length && a.all fun x => a.count x == b.count x
def World.block (w : World P) (par : Nat) (vs : List Nat) (ok : Bool) : World P := Id.run do
  let B := w.blks[par]!; let h := B.bs.length; let id := w.blks.size
  let mut txs : List (PTx T) := []; let mut kept : List Nat := []; let mut w := w
  for v in vs do
    let some V := w.vers[v]? | continue
    let cur := B.bs ++ [⟨h, .atom "blk" id, txs⟩]
    if !ok || (B.ids.contains V.ab && admits w.cfg.E cur h V.x) then
      txs := txs ++ [flipTx P w.cfg V.x]; kept := kept ++ [v]
    else
      let a := w.apprs[V.ap]!; let real := (a.d.eff.ins.filter (a.asked.contains ·.note.cm)).map fun i => nfPair (i.mk') V.x.epoch
      if a.w != 0 && a.host && B.ids.contains V.ab && admits w.cfg.E cur h { V.x with pairs := real, chg := num 0 } then
        let paid := a.disp.all fun (fp, _) => B.vs.any fun (y, _) => let z := w.apprs[w.vers[y]!.ap]!; z.w == a.w && z.disp.any (·.1 == fp)
        for (o, _) in B.vs ++ kept.map (·, h) do
          let O := w.vers[o]!
          if O.ap != V.ap && O.x.words.any V.x.words.contains then
            w := w.flag (if w.apprs[O.ap]!.w != 0 then (if O.raw || V.raw then "count: void after a hostile host or prover" else if w.apprs[O.ap]!.w != a.w then (if paid then "void: by another payer on a paid link" else "extra void: by another payer")
                else if w.vers[max o v]!.anc.contains w.vers[min o v]!.anc.head! then "void: a copy clashes with a version that it knows" else "count: void by a blind copy") else
              if a.to.all (w.addrs[·.1]!.w != 0) && (know (w.frame [.chain, .pool, .reads]) true).forge w.apprs[O.ap]!.d.eff.toW then "void: by a stranger"
              else if a.job || w.burnt.contains a.w then "count: void after a hostile host or prover"
              else if paid then "void: by a holder on a paid link"
              else "extra void: by a holder")
  let w' := { w with blks := w.blks.push ⟨B.ids ++ [id], B.bs ++ [⟨h, .atom "blk" id, txs⟩], B.vs ++ kept.map (·, h), B.ok && ok,
    B.sp ++ kept.flatMap fun v => let a := w.apprs[w.vers[v]!.ap]!; a.d.eff.ins.map fun i => (i.note.cm, i.mk', a.w, h)⟩ }
  if ok then World.show { w' with tip := id, now := max w.now h } .chain (tup [num par, tup (kept.map (w.vers[·]!.x.toW))]) else w'
def World.idle (w : World P) : Nat → World P
  | 0 => w | n+1 => (w.block w.tip [] true).idle n
def World.sync (w : World P) (p : Nat) (k : Adv) (s : Srv) : Tr (World P) := do
  let sn := w.snap p k; let b := s.tip.getD w.tip
  let (x, lied, w) ← w.call "sync" p s 0 (P.sync .host (P.key .host (seed p)) (w.view b p s) sn.st)
  match x with
  | .error e => World.no { w with okSync := w.okSync.filter (· != p) } s!"sync: {e}"
  | .ok (r, st) =>
    let new := if lied || sn.lied.isSome || p == 0 then [] else
      (r.got.filter (·.note.v > 0)).map fun c => (p, c.note.cm, (w.blks[b]!.bs.getD c.ht default).hash)
    let w := if lied && p != 0 && r.live.any (fun c => !(w.blks[b]!.bs.getD c.ht default).holds c.note.cm) then w.flag "extra sound: phantom credit under true headers" else w
    pure { w.save k sn st lied s r with acked := (new ++ w.acked).eraseDups, okSync := p :: w.okSync }
def aOwner : Owner T := ⟨vk (.atom "adv" 1), .atom "adv" 2, .atom "adv" 3, nil0, some (.atom "adv" 1)⟩

/-- hashes whose only fresh input is words of under 128 bits in all, cut from this step's coins: on terms they never clash -/
def shortCoin (t : Nat) (x : T) : List Nat :=
  let fresh := fun (z : T) => (subterms z).any fun u => match u.f with | .atom "coin" n => n / 10000 == t | _ => false
  ((subterms x).toList.filterMap fun y => if !(y.f matches .h _ | .ek | .prp) then none else
    let l := (y.a.flatMap fun z => let p := lst (unfix z); if p.isEmpty then [z] else p).filter fresh
    if !l.isEmpty && l.all (·.f matches .cut _) && (l.map Term.bits).sum < 128 then some (l.map Term.bits).sum else none).eraseDups
def World.issue (w : World P) (p : Nat) (k : Adv) (q : Nat) (m : T) (s : Srv) : Tr (World P) := do
    let sn := w.snap p k
    let s := if s.failAt == some 0 then { s with tip := some sn.tip } else s      -- when the server fails at once: the headers of the last view
    let b := s.tip.getD w.tip
    let (x, lied, w) ← w.call "issue" p s 1 (P.issue (P.key .issue (seed p)) (w.view b 9 s) m sn.st)
    let w := if p == 0 then w.show .adv m else w
    match x with
    | .error e => (if q == 0 then w.show .adv (num 0) else w).no s!"issue: {e}"
    | .ok (a, st) =>
      let (y, w) ← w.devRun 2 (P.shown (seed p) a.ev)
      let w := if y.toOption != some a.fp then w.flag "live: the device does not show an honest address" else w
      let w := if p != 0 && w.addrs.any (fun x => x.host && x.a.fp == a.fp) then
        w.flag (if w.addrs.any (fun x => x.a.fp == a.fp && sn.anc.contains x.t) then "repeat: a copy reissues an address that it knows" else "count: reissue by a blind copy") else w
      let w := (shortCoin w.t a.fp).foldl (fun w b => w.flag s!"count: an address is drawn from {b} bits") w
      let w := if (shortCoin w.t a.fp).any (· < P.names) then w.flag "form: fewer bits drawn than names declared" else w
      let w := if size a.fp < min 256 (128 + P.names) then w.flag "form: fingerprint under min(256, 128 + names) bits" else w
      let w := { w.save k sn st lied s with addrs := w.addrs.push ⟨p, a, q, q == 0 || p == 0, true, w.ht, w.snaps.size⟩, seen := w.seen.push (p, m) }
      pure (w.show (if q == 0 || p == 0 then .adv else .link) (tup [m, a.str, a.fp]))
def extOk (_ : World P) (p : Nat) (f : Eff T) : Bool := f.ext.all fun o => (o.f matches .atom "adv" _) || ownCoin (seed 0) o || ownCoin (seed p) o

def World.step0 (w : World P) : Move → Tr (World P)
  | .issue p k q ka s => do
    let sq := w.snap q ka
    let (x, lied, w) ← w.call "hello" q {} 0 (P.hello (P.key .host (seed q)) (w.view w.tip) sq.st)
    let .ok (m, st) := x | w.no "hello"
    (if m == nil0 then w else w.save ka sq st lied {}).issue p k q m s
  | .askAs p k m => if w.K.forge m then w.issue p k 0 m {} else w.no "A cannot build it"
  | .addr str fp q => if !w.K.forge (tup [str, fp]) then w.no "A cannot build it" else
      pure { w with addrs := w.addrs.push ⟨((w.addrs.find? fun x => x.w != 0 && x.a.fp == fp).map (·.w)).getD 0, ⟨str, fp, nil0⟩, q, true, false, w.ht, 1000000⟩ }
  | .forge x => if !w.K.forge x.toW then w.no "A cannot build it" else
      pure { w with apprs := w.apprs.push default, vers := w.vers.push ⟨w.apprs.size, default, 1000000, x, true, []⟩ }
  | .fetch q s => do let (_, _, w) ← w.call "fetch" 0 s 0 (round [q]); pure w
  | .sim p k own to ins vin s => if !w.K.forge (P.key .host (seed p)) || !to.all (fun x => w.addrs[x.1]?.any fun a => a.held || (w.att.contains p && a.asker == p)) then w.no "A cannot build it" else do
    let sn := w.snap (if own then 100 + p else p) k; let v := w.view (s.tip.getD w.tip) p s; let hk := P.key .host (seed p)
    let (x, _, w) ← w.call "" p s 0 (P.sync .host hk v sn.st) true
    let .ok (rc, st) := x | w.no "sim"
    let some r := w.req { sn with last := rc } to ins vin | w.no "void move"
    let w : World P := { w with addrs := (to.map (·.1)).foldl (fun l i => l.modify i fun (y : AddrI) => { y with held := true }) w.addrs }
    let w := (r.ext.toList ++ r.to.map (·.1)).foldl (·.show .adv ·) w
    let (x, _, w) ← w.call "" p s 1 (P.send hk v r st) true
    let .ok (d, st) := x | w.no "sim"
    let (x, _, w) ← w.call "" p s 2 (P.prove hk v d 1 st) true
    let (u, st) := x.toOption.getD (⟨w.ht, 1⟩, st)
    pure { w with sims := (d, u) :: w.sims, snaps := w.snaps.push ⟨100 + p, st, rc, none, false, false, w.t, 0, [], 0⟩ }
  | .build p k to ins => do
    let sn := w.snap p k
    let some r := w.req sn to ins 0 | w.no "void move"
    let (x, lied, w) ← w.call "send" p {} 0 (P.send (P.key .host (seed p)) (w.view w.tip p) r sn.st)
    match x with | .error e => w.no s!"send: {e}" | .ok (_, st) => pure { w.save k sn st lied {} with drafts := (p, to.map (·.1), r.ins.map (·.note.cm), w.ht, none) :: w.drafts }
  | .pay p k to ins vin s => do
    let sn := w.snap p k; let b := s.tip.getD w.tip
    let some r := (w.req sn to ins vin).filter fun _ => p != 0 || to.all (w.addrs[·.1]!.held) | w.no "void move"
    let w := { w with seen := w.seen ++ (r.to.map fun (x : T × Nat × T) => (p, x.1)).toArray }
    let (x, lied, w) ← w.call "send" p s 0 (P.send (P.key .host (seed p)) (w.view b p s) r sn.st)
    match x with
    | .error e => w.no s!"send: {e}"
    | .ok (d, st) =>
      let w := w.save k sn st lied s
      let (y, w) ← w.devRun 1 (P.check (seed p) d.eff d.ev)
      match y with
      | .error e => w.no s!"check: {e}"
      | .ok ds =>
        if !(perm ds.to (to.map fun ((a, v, _) : Nat × Nat × Nat) => (w.addrs[a]!.a.fp, v)) && dateOk w ds && signed P p d.eff &&
            d.eff.vout == 0 && d.eff.cap ≤ r.cap && d.eff.ext == r.ext && d.eff.vin == vin) then w.no "user refuses" else
        let w := (shortCoin w.t d.eff.toW).foldl (fun w b => w.flag s!"{if b < 64 then "repeat" else "count"}: payment words are drawn from {b} bits") w
        let w := if ds.date.isSome then w.flag "note: the user checks a date" else w
        let w' := { w with apprs := w.apprs.push ⟨p, d, ds.to, true, to, p == 0, sn.intact && !lied, r.ins.map (·.note.cm)⟩
                           drafts := (p, to.map (·.1), r.ins.map (·.note.cm), w.ht, some w.apprs.size) :: w.drafts }
        if s.cold then pure w' else w'.prove (some 0) w.apprs.size 1 s
  | .prove k ap fee s => if ap < w.apprs.size && w.apprs[ap]!.host then w.prove k ap fee s else w.no "void move"
  | .sync p k s => w.sync p k s
  | .mine vs back => let B := w.top
    if back == 1000 then pure ((w.block w.tip vs true).idle P.lag) else if back ≥ B.ids.length then w.no "void move" else pure (w.block B.ids[B.ids.length - 1 - back]! vs true)
  | .onto b => if b < w.blks.size && w.blks[b]!.ok then pure ({ w with tip := b }.show .chain (num b)) else w.no "void move"
  | .fake vs => pure (w.block w.tip vs false)
  | .idle n => pure (w.idle n)
  | .alien p i => do
    let some c := (w.req (w.snap p (some 0)) [] [i] 2).bind (·.ins.head?) | w.no "void move"
    let z := fun j => Term.atom "alien" (w.t * 10 + j)
    let f : Eff T := { ins := [c.toIn (z 0)], au := c.own, vout := c.note.v, outs := [], fc := ⟨z 1, 0, z 2, z 3⟩, cap := 0, theta := z 4, al := z 5, memo := nil0 }
    pure ({ w with apprs := w.apprs.push ⟨p, ⟨f, nil0, nil0⟩, [], false, [], false, false, []⟩ }.release w.apprs.size ⟨w.ht, 0⟩ w.tip true)
  | .give a => match w.addrs[a]? with
    | some x => pure ({ w with addrs := w.addrs.modify a ({ · with held := true }) }.show .adv (tup [x.a.str, x.a.fp]))
    | none => w.no "void move"
  | .reveal p l => pure (World.show { w with burnt := if l == .host then p :: w.burnt else w.burnt } .adv (P.key l (seed p)))
  | .corrupt p => pure ((w.seen.toList.filter (·.1 == p) ++ (w.addrs.toList.filter (·.w == p)).map fun x => (p, x.a.str)).foldl (·.show .adv ·.2)
      ({ w with att := p :: w.att, burnt := p :: w.burnt, addrs := w.addrs.mapIdx (fun i (x : AddrI) => { x with held := x.held || x.w == p || w.apprs.any fun a => a.w == p && a.to.any (·.1 == i) })
                apprs := w.apprs.map fun (a : Appr) => { a with job := a.job || a.w == p } }.show .adv (P.key .host (seed p))))
  | .detach p => pure { w with att := w.att.filter (· != p) }
  | .job ap => match w.apprs[ap]? with
    | some a => pure ({ w with apprs := w.apprs.modify ap ({ · with job := true }) }.show .adv { a.d.eff with memo := nil0 }.toW)
    | none => w.no "void move"
  | .file f u => if !(w.K.forge f.toW && signed P 0 f && extOk w 0 f) then w.no "A cannot build it" else
      pure ({ w with apprs := w.apprs.push ⟨0, ⟨f, nil0, nil0⟩, [], false, [], true, false, []⟩ }.release w.apprs.size u w.tip true)
  | .press p f ev => if !(w.att.contains p && w.K.forge (tup [f.toW, ev]) && signed P p f && extOk w p f) then w.no "A cannot build it" else do
      let (y, w) ← w.devRun 1 (P.check (seed p) f ev)
      match y with
      | .error e => w.no s!"check: {e}"
      | .ok ds => if !dateOk w ds then w.no "user refuses" else
        pure { w with apprs := w.apprs.push ⟨p, ⟨f, ev, nil0⟩, ds.to, false, [], true, false, []⟩, hostile := true }
  | .raw ap u b => if ap < w.apprs.size && (w.apprs[ap]!.job || w.K.forge w.apprs[ap]!.d.eff.toW) then
      let w := if w.apprs[ap]!.job || w.burnt.contains w.apprs[ap]!.w then w else w.flag "sound: a lower key re-proves or bumps a payment"
      pure ({ w with hostile := w.hostile || w.apprs[ap]!.w != 0 }.release ap u (b.getD w.tip) true) else w.no "void move"
  | .shown p str ev => if !(w.att.contains p && w.K.forge (tup [str, ev])) then w.no "A cannot build it" else do
      let (y, w) ← w.devRun 1 (P.shown (seed p) ev)
      match y with
      | .error e => w.no s!"shown: {e}"
      | .ok fp => pure { w with addrs := w.addrs.push ⟨p, ⟨str, fp, ev⟩, 0, true, false, w.ht, 1000000⟩, hostile := true }
  | .xport p r => if !(w.att.contains p && w.K.forge r) then w.no "A cannot build it" else do
      let (y, w) ← w.devRun 1 (P.xport (seed p) r)
      pure (w.show .adv (opt y.toOption))
  | .put k v => if P.regOk k v && w.K.forge (tup [k, v]) then pure { w with reg := (k, v) :: w.reg } else w.no "A cannot build it"
  | .ack a => match w.addrs[a]? with
    | none => w.no "void move"
    | some x =>
      let mine := w.vers.toList.zipIdx.filter fun (v, _) => w.apprs[v.ap]!.w == 0
      let got := (w.snap x.w (some 0)).last.got.filter (·.addr == some x.a.fp)
      pure (w.show .adv (tup (num (if w.okSync.contains x.w then 1 else 0) :: got.flatMap fun c =>
        (mine.filter (·.1.x.words.contains c.note.cm)).map fun (_, i) => tup [num i, num c.note.v])))
  | .tell ap => do
    let some (_, h) := w.top.vs.find? (w.vers[·.1]!.ap == ap) | w.no "void move"
    let p := w.apprs[ap]!.w
    let some (a, v, t) := w.apprs[ap]!.to.head? | w.no "void move"
    let (x, _, w) ← w.call "tell" p {} 0 (P.tell (P.key .outview (seed p)) (w.view w.tip p) ⟨w.addrs[a]!.a.fp, v, txt t, h, (w.apprs[ap]!.d.eff.outs.find? (·.note.v == v)).map (·.note.cm)⟩ P.nil)
    match x with | .error e => w.no s!"tell: {e}" | .ok d => pure (w.show .adv d)
  | .note _ => pure w
  | .wipe => pure { w with reg := [] }
  | .replay t => pure { w with again := some t }
def World.step (w : World P) (m : Move) : Tr (World P) :=
  let w := if m matches .file .. | .press .. | .raw .. | .sim .. | .forge .. | .shown .. | .addr .. | .put .. | .xport .. | .askAs .. then w.cacheK else w
  let tr := { w with t := w.t + 1, res := none, det := false, moves := m :: w.moves }.step0 m
  let l := ((tr.flat 1).map (·.2)).filter fun x => x.det && x.vers.size > w.vers.size
  let clear := (l.map fun x => pattern [x.vers.back!.x.toW]).eraseDups.length > 1
  tr.bind fun w' => let w' := if clear then w'.flag "repeat: a small value drawn from keys shows in clear" else w'
    .leaf (match m with | .replay _ => w' | _ => { w' with again := none })
def World.steps (w : World P) : List Move → Tr (World P)
  | [] => pure w
  | m :: r => (w.step m).bind (·.steps r)

/-- the keys that version v adds to the tables read so far -/
def World.newKeys (w : World P) (v : Nat) : List T :=
  let ds := ((w.sess.toList.flatMap (·.2.2.flatten)).filter fun q => q.kind == 0 && q.db.name != "#reg").map (fun q => { q.db with top := w.ht }) |>.eraseDups.mergeSort (·.name ≤ ·.name)
  let id := w.vers[v]!.x.id
  (ds.flatMap fun d => let o := table P w.cfg.E d (w.top.bs.map fun b => { b with txs := b.txs.filter (·.id != id) })
    ((table P w.cfg.E d w.top.bs).filter (!o.contains ·)).map (·.1)).eraseDups

end Pay
