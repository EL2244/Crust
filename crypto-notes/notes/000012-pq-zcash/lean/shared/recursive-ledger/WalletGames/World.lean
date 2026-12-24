import WalletGames.Syntax
/-! Wallet games: the world, the truth, the user. Ghost fields are the game's memory; no program reads them. -/
namespace LedgerRules.HushGames
inductive Game | loss | once | consent | keys | «show» | told | live | quiet | hush deriving DecidableEq, Repr
variable {N : Net} {P : Prog N}
/-- mem: place to honest party; none: the coalition's -/
structure Grp (N : Net) where (label : N.I) (t : Nat) (mem : List (Option Nat))
structure Env (N : Net) where (seeds : List N.I) (grps : List (Grp N))
def Grp.hon (g : Grp N) : List Nat := g.mem.filterMap id
def Grp.bad (g : Grp N) : Nat := g.mem.count none
def Env.wf (E : Env N) : Bool := E.seeds.Nodup && E.seeds.all N.atom && (E.grps.map (·.label)).Nodup &&
  E.grps.all fun g => g.hon.Nodup && g.hon.all (· < E.seeds.length) && g.bad < g.t && g.t ≤ g.mem.length && 2 ≤ g.mem.length && N.fits g.label g.t g.mem.length
abbrev Chain (N : Net) := List N.Blk
abbrev Box (N : Net) := List (Item N.I × Nat)
def sumV (l : List (Item N.I)) : Int := (l.map fun x => (x.to.2.1 : Int)).sum
def grow (k : N.Key) (c : Chain N) (b : N.Blk) (y : Box N) (x : N.Tx) : Box N :=
  y.filter (!N.hit k c b x ·.1) ++ ((N.made k c b x).filter fun i => y.all (·.1.id != i.id)).map (·, c.length + 1)
/-- The credit: items with the length at which they were made, read from height born -/
def credit (k : N.Key) (born : Nat) : Chain N → Box N
  | [] => []
  | b :: c => ((N.txs b).foldl (grow k c b) (credit k born c)).filter fun e => born < e.2
/-- each tx of b with the box before it -/
def walk (k : N.Key) (born : Nat) (c : Chain N) (b : N.Blk) : List (N.Tx × Box N) :=
  (N.txs b).zip ((N.txs b).scanl (grow k c b) (credit k born c))
def spentIn (k : N.Key) (born : Nat) (c : Chain N) (b : N.Blk) : List N.I := ((walk k born c b).filter fun y => y.2.any (N.hit k c b y.1 ·.1)).map (N.txid ·.1)
def spentBy (k : N.Key) (born : Nat) : Chain N → List N.I | [] => [] | b :: c => spentIn k born c b ++ spentBy k born c
def led (k : N.Key) (born : Nat) : Chain N → Box N × List N.I
  | [] => ([], []) | b :: c => let y := led k born c
    (((N.txs b).foldl (grow k c b) y.1).filter fun e => born < e.2,
     (((N.txs b).zip ((N.txs b).scanl (grow k c b) y.1)).filter fun y => y.2.any (N.hit k c b y.1 ·.1)).map (N.txid ·.1) ++ y.2)
def spentF {N : Net} (k : N.Key) (born : Nat) (c : Chain N) := (led k born c).2
@[csimp] theorem spent_fast : @spentBy = @spentF := by
  funext N k born c; suffices led k born c = (credit k born c, spentBy k born c) by simp [spentF, this]
  induction c with | nil => rfl | cons b c i => simp [led, i, credit, spentBy, spentIn, walk]
def mined (c : Chain N) : List N.I := c.flatMap fun b => (N.txs b).map N.txid
def tipOf (c : Chain N) : N.I := (c.head?.map N.id).getD N.gen
def weight (c : Chain N) : Nat := (c.map (N.work · + 1)).sum
def under (a c : Chain N) : Bool := a.length ≤ c.length && tipOf (c.drop (c.length - a.length)) == tipOf a
def young (c : Chain N) (now : Nat) : Bool := (c.take 11).any (now ≤ N.time · + 900)
/-- The user's test of a payment: pages s, act a -/
def Pay.fits {I} [DecidableEq I] (s a : Pay I) : Bool := s.src == a.src && s.to.isPerm a.to && s.out == a.out && s.cap ≤ a.cap && s.till ≤ a.till &&
  a.total.elim (!a.to.isEmpty || a.out != 0) (s.total == some ·)
def Pay.cost {I} (a : Pay I) : Int := (a.to.map fun x => (x.2.1 : Int)).sum + a.cap
inductive Tok (P : Prog N) | boot (born upto : Nat) (cold : Bool) | stale | start | opt (s : Nat) | tick | net (s : Nat) (hs : List N.Hdr) (pf : List N.Pf) (x : P.Msg)
  deriving DecidableEq
/-- an act in this life. tx: the one txid it may ask for; owe: the last length of a debt of the liveness clause, t0: length from which it counts -/
structure Arm (N : Net) where (id : Nat) (tx : Option N.I) (again : Bool) (co : N.I) (owe : Option Nat) (t0 top : Nat) (ms : List Nat := [])
/-- follows a disk or an image -/
structure Line (P : Prog N) where
  (know : List (Nat × N.I) := []) (opt stop : List Nat := []) (sig : List (N.I × Nat) := []) (nay : List N.I := []) (sh : List (N.I × N.I) := []) (words : List Nat := []) (mix edit cold : Bool := false)
  -- sh: txid, tip at its first request and at each release; words: acts, drops, boots, sleeps
  (pub : List (Nat × N.I × Tok P) := []) (said : List (N.I × List (Nat × (P.Get ⊕ List Nat))) := [])
structure Host (P : Prog N) where
  (own : Nat) (grp : Option Nat) (born upto : Nat) (st : P.St) (ln : Line P)
  (armed : List (Arm N) := []) (last : Nat) (got ok : Option Nat := none) (began : Bool := false) (heard : List N.Hdr := []) (gots : List (N.I × Nat) := []) (once : List N.I := [])
  shown : Option (N.I × Nat × List N.I × List (Nat × Fate)) := none   -- tip, time, sent, acts
  (gets : List P.Get := []) (fair passes beat : Nat := 0) (on : List Nat := []) (file : Bool)
/-- a request of an honest host (use: for a payment that it was told; lie: of a hostile host); ans: the device's answer once the user decided -/
structure Rec (P : Prog N) where
  (h m id : Nat) (who : Option Nat) (q : P.Req) (scr : Option (Scr N.I)) (lie use : Bool)
  (know : List (Nat × N.I)) (seen : Chain N) (key : Option (List N.I × N.I × N.I × Bool × List Nat))
  (ans : Option (Option (P.Rep × Sigs N.I)) := none) (back no : Bool := false) (round : Nat := 0)
structure World (P : Prog N) where
  (now : Nat := 0) (chains : List (Chain N) := [[]]) (best : Chain N := [])
  (hosts snaps : List (Host P) := []) (files : List P.File := []) (vault : List ((Nat × Nat) × N.Ro) := [])
  (acts : List (Act N.I) := []) (means : List (Nat × Nat) := []) (told : List Nat := []) (recs : List (Rec P) := [])
  (forms : List (Option (List (Bool × N.I) × List Int) × N.Form) := []) (dead : List N.I := []) (alarm : List Game := [])
variable (E : Env N) (w : World P)
def World.ring (g : Game) (ok : Bool) : World P := if ok then w else { w with alarm := g :: w.alarm }
def World.chain (i : N.I) : Option (Chain N) := w.chains.find? (tipOf · == i)
def Rec.yes (r : Rec P) : Bool := r.ans.any (·.isSome)
def Rec.pay (r : Rec P) : Option (Pay N.I) := match r.scr with | some (.pay x _) => some x | _ => none
def Rec.till (r : Rec P) : Nat := (r.pay.map (·.till)).getD 0
def World.till (m : N.I) : Nat := ((w.recs.filter (P.about ·.q == m)).map (·.till)).foldr max 0
def World.asked (id : Nat) (m : N.I) : Bool := w.recs.any fun r => r.use && r.id == id && P.about r.q == m
def World.issued : Sigs N.I := w.recs.flatMap fun r => (r.ans.join.map (·.2)).getD []
/-- Signature box -/
def sigOk (s : Sigs N.I) : Bool := s.all fun x => w.issued.contains x || E.seeds.all (!N.mine · (E.grps.map (·.label)) x.1)
def World.pay (id : Nat) : Option (Pay N.I) := match w.acts[id]? with | some (.pay x ..) => some x | _ => none
/-- approved presses on a txid: party, act id, what the act means -/
def World.pressed (m : N.I) : List (Rec P × Pay N.I) := w.recs.filterMap fun r =>
  if r.yes && r.pay.isSome && P.about r.q == m then (w.pay r.id).map (r, ·) else none
def World.joined (p : Nat) (l : N.I) : List (N.I × Option N.Key) := w.recs.filterMap fun r => match r.scr with
  | some (.enrol l' a ..) => if r.yes && r.who == some p && l == l' then some (a, (P.ros r.q).map N.many) else none | _ => none
/-- a group's key, once all its honest members approved one avk -/
def Grp.key (g : Grp N) : Option N.Key := (g.hon.head?.bind fun p => (w.joined p g.label).find? fun y =>
  g.hon.all fun p => (w.joined p g.label).any (·.1 == y.1)).bind (·.2)
/-- key, honest holders, presses that it takes from them -/
abbrev Acc (N : Net) := N.Key × List Nat × Nat
def ones (p : Nat) : List (Acc N) := E.seeds[p]?.toList.flatMap fun s => (List.range N.accts).map fun i => (N.one s i, [p], 1)
def shared (g : Grp N) : List (Acc N) := (g.key w).toList.map (·, g.hon, g.t - g.bad)
def accs : List (Acc N) := (List.range E.seeds.length).flatMap (ones E) ++ E.grps.flatMap (shared w)
def Host.g (h : Host P) : Option (Grp N) := h.grp.bind (E.grps[·]?)
def Host.accs (h : Host P) : List (Acc N) := (h.g E).elim (ones E h.own) (shared w)
def Host.who (h : Host P) (m : Nat) : Option Nat := (h.g E).elim (if m = 0 then some h.own else none) (·.mem[m]?.join)
def keyOf (a : N.I) : Option (Acc N) := (accs E w).find? (N.avk ·.1 == a)
/-- the device under the tag box: a tag that it never gave is refused -/
def devB (p : Nat) (q : P.Req) (co : N.I) : Option (Scr N.I × P.Rep × Sigs N.I) := E.seeds[p]?.bind fun s =>
  if (P.tags q).all fun x => x.2 != N.mac s x.1 || w.recs.any fun r => r.who == some p && (P.tags r.q).all (·.2 != x.2) && r.ans.join.any (P.gave ·.1 |>.contains x.2) then
    (P.dev s q co).bind fun y => (N.read y.1).map (·, y.2) else none
def Act.src {I} : Act I → Option I | .pay x .. => some x.src | .addr a _ => some a | .serv _ => none
def named (p : Nat) (a : N.I) (l : Bool × N.I) : Bool := if l.1 then (ones E p).zipIdx.any fun k => N.avk k.1.1 == a && N.nm k.2 == l.2 else
  a == l.2 && E.grps.any fun g => (g.key w).any (N.avk · == a)
/-- The user: p approves pages s for act id. Members compare off the host: a founding ends when all read one avk (then on the copies); one name each time an act is said. -/
def approves (p id : Nat) : Scr N.I → Bool
  | .pay s rest => rest == 0 && w.means.contains (p, id) && (w.pay id).any (fun a => Pay.fits { s with src := a.src } a && s.lab.any (named E w p a.src)) &&
      w.recs.all fun r => !r.yes || r.id != id || r.round != w.told.count id || r.pay.all (·.name == s.name)
  | .addr _ _ _ l => w.means.contains (p, id) && match w.acts[id]? with | some (.addr a _) => named E w p a l | _ => false
  | .one i _ => i < N.accts | .view a => E.grps.all fun g => (w.joined p g.label).all (·.1 != a) || (g.key w).any (N.avk · == a)
  | .part l => E.grps.any fun g => g.label == l && g.hon.contains p
  | .enrol l a t n => E.grps.any fun g => g.label == l && (g.key w).all (N.avk · == a) && g.hon.contains p && g.t == t && g.mem.length == n
def Host.fresh (h : Host P) (c : Chain N) : Bool := h.got.isSome && (h.shown.bind (w.chain ·.1)).all (weight · ≤ weight c) && (h.ok.any (w.now ≤ · + 600) || young c w.now && h.got.any (w.now ≤ · + 900))
/-- a true birthday: nothing of the host's accounts lies below it -/
def bornOk (h : Host P) : Bool := (h.accs E w).all fun k => w.chains.all fun
  | [] => true | b :: c => h.born ≤ c.length || (N.txs b).all fun x => (N.made k.1 c b x).isEmpty
/-- inputs of requests that are neither past their end nor dropped, nor refused unsigned, here -/
def locked (h : Host P) (l : Nat) (f : Rec P → Bool) : List N.I := w.recs.flatMap fun r => if r.use && f r && l ≤ w.till (P.about r.q) && !h.ln.stop.contains r.id &&
    (!h.ln.nay.contains (P.about r.q) || h.ln.sig.contains (P.about r.q, h.own)) then P.ins r.q else []
/-- for some j ≤ maxIn, the j largest ripe free items of key k pay for x, fee included, and x.till is at least life + 8 past the tip -/
def afford (h : Host P) (k : N.Key) (x : Pay N.I) (lane : Bool) (f : Rec P → Bool) (only : N.I → Bool) : Bool := let l := w.best.length
  let v := ((credit k h.born w.best).filter fun e => only e.1.id && (e.1.kind != 0) == lane && N.ripe e.1 e.2 l && !(locked w { h with ln.stop := h.ln.stop.filter fun j => h.armed.all (·.id != j) } l f).contains e.1.id).mergeSort (·.1.to.2.1 ≥ ·.1.to.2.1)
  l + N.life + 8 ≤ x.till && (List.range (N.maxIn + 1)).any fun j => N.can k w.best (v.take j) x lane &&
    x.total.elim (!x.to.isEmpty || x.out != 0) fun t => sumV ((v.take j).map (·.1)) == t
end LedgerRules.HushGames
