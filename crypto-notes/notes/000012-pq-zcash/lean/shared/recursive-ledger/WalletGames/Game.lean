import WalletGames.GameRings
/-! Wallet games: the coalition's moves, and what it means to meet a game. It may write any word; only the boxes bind it. -/
namespace LedgerRules.HushGames
variable {N : Net} {P : Prog N}
inductive Move (P : Prog N)
  /-- host i starts on the disk of snapshot src (left case) (adv: advice lost or edited) or on any keyed files listed in src (right case); ro: a member's copy if the own is lost; on: devices at hand -/
  | boot (i own : Nat) (grp : Option Nat) (born upto : Nat) (src : Nat ⊕ List Nat) (adv : Option (Option P.Adv)) (ro : Option N.Ro) (on : List Nat) (co : N.I)
  | image (i j : Nat) | lose (p g : Nat) | wait (d : Nat)
  | act (i : Nat) (a : Act N.I ⊕ Nat) (sure : Bool) (co : N.I)    -- a new act (sure: no lapsed payment anew), or act id again (sure: to the host only)
  | drop (i id : Nat) (co : N.I) | look (i : Nat) (co : N.I) | stale (i : Nat) (co : N.I) | tick (i : Nat) (co : N.I)
  | new (a : Act N.I) | mean (id : Nat) | lie (p id : Nat) (q : P.Req)   -- on a hostile host
  | press (k : Nat) (co : N.I) (no : Bool)
  | reply (i m k : Nat) (co : N.I) | forge (i m : Nat) (q : P.Req) (r : Option (P.Rep × Sigs N.I)) (co : N.I)
  | net (i s : Nat) (hs : List N.Hdr) (pf : List N.Pf) (x : P.Msg) (co : N.I)
  | mine (par : N.I) (b : N.Blk) (wit : N.Wit)
  | pass (i : Nat) (slow : Bool) (co : N.I)
variable (E : Env N) (w : World P)
def put (i : Nat) (h : Host P) : World P :=
  { w with hosts := if i < w.hosts.length then w.hosts.set i h else w.hosts ++ [h], recs := w.recs.map fun r => if r.h == i then { r with back := true } else r }
/-- users act on open accounts; a group's address is asked for once each honest member holds the roster -/
def sayable (a : Act N.I) : Bool := a.src.all (keyOf E w · |>.isSome) && match a with
  | .addr s _ => E.grps.zipIdx.all fun (g, j) => (g.key w).all (N.avk · != s) || g.hon.all fun p => (w.vault.lookup (p, j)).isSome
  | .pay x .. => x.to.all fun t => t.2.1 == 0 || x.strs.any (N.fpOf · == t.1) | _ => true
def tell (id : Nat) (a : Act N.I) : World P := { w with means := (((a.src.bind (keyOf E w)).map (·.2.1)).getD []).map (·, id) ++ w.means, told := id :: w.told }
def move : Move P → Option (World P)
  | .boot i own grp born upto src adv ro on co => do
    let g := grp.bind (E.grps[·]?); guard (i ≤ w.hosts.length && own < E.seeds.length && grp.all fun _ => g.any (·.hon.contains own))
    let sn := src.getLeft?.bind (w.snaps[·]?); let d := sn.map (P.disk ·.st)
    let fs := (d.map (·.1)).getD ((src.getRight?.getD []).filterMap (w.files[·]?)); let k := g.bind (·.key w)
    let r := (grp.bind fun j => w.vault.lookup (own, j)).map (·, true) <|> (ro.filter fun x => k.any (N.avk · == N.avk (N.many x))).map (·, false)
    let me := sn.filter fun s => s.own == own && s.grp == grp && s.born == born; let fair := ((me.filter fun _ => adv.isNone).map (·.quit.fair - P.bound.1)).getD 0
    let ln : Line P := (me.map (·.ln)).getD { mix := !fs.isEmpty, edit := sn.isSome, cold := sn.isSome }
    let y := P.boot ⟨g.map fun g => (g.label, g.t, g.mem.length), born, upto, (g.map (·.mem.idxOf (some own))).getD 0⟩ fs ((adv.getD (d.map (·.2))).getD P.adv0) r
    let file := r.any fun r => r.2 || w.vault.any fun v => some v.1.2 == grp && v.2 == r.1
    let h : Host P := { own, grp, born, upto, st := y.1, ln := { ln with words := 2 :: ln.words, edit := ln.edit || adv.join.isSome, cold := ln.cold || adv.isSome }, last := w.now, on := if file || r.isNone then on else [], file, fair }
    pure (close E (put w i h) i co h (P.tip y.1) (some (.boot born upto adv.isSome)) y.2)
  | .image i j => (w.snaps[j]?.filter fun _ => i ≤ w.hosts.length).map fun s => put w i { s.reset with gets := [], on := [] }
  | .lose p g => if w.vault.any fun v => v.1.2 == g && v.1.1 != p then some { w with vault := w.vault.filter (·.1 != (p, g)), hosts := w.hosts.map fun h => if h.own == p then { h.reset with on := [] } else h } else none
  | .wait d => some { w with now := w.now + d }
  | .act i a sure co => do
    let h ← w.hosts[i]?; let id := a.getRight?.getD w.acts.length; let x ← a.elim some (w.acts[·]?)
    guard (h.shown.isSome && sayable E w x && x.src.all fun s => (h.accs E w).any (N.avk ·.1 == s))
    guard (a.isLeft || h.shown.any fun s => w.now ≤ s.2.1 + 600 && s.1 == P.tip h.st && s.2.2.2.lookup id != some .paid && (mined ((w.chain s.1).getD [])).all fun m => !w.asked id m && (w.pressed m).all (·.1.id != id))
    pure (feed E i co (if a.isRight && sure then w else tell E { w with acts := w.acts ++ a.getLeft?.toList } id x) (.act id x (a.isRight || !sure) (if N.fixed then h.on.filter (h.who E · |>.isSome) else [])))
  | .drop i id co => (w.hosts[i]?.filter (·.shown.isSome)).map fun h => feed E i co { w with means := w.means.filter (· != (h.own, id)), hosts := w.hosts.map (·.arms fun a => if a.id == id then { a with owe := none } else a) } (.drop id)
  | .look i co => some (feed E i co w .look) | .stale i co => some (feed E i co w .stale) | .tick i co => some (feed E i co w .tick)
  | .new a => if sayable E w a then some { w with acts := w.acts ++ [a] } else none
  | .mean id => w.acts[id]?.map (tell E w id)
  | .lie p id q => some { w with recs := w.recs ++ [⟨0, 0, id, p, q, none, true, false, [], [], none, none, true, false, 0⟩] }
  | .press k co no => some (answer E w k co no)
  | .reply i m k co => do let h ← w.hosts[i]?; let r ← w.recs[k]?; let a ← r.ans; guard (r.who == h.who E m && (a.isSome || r.h == i && !r.back) && (!r.lie || r.pay.isNone)); pure (feed E i co w (.rep m r.q a))
  | .forge i m q r co => do let h ← w.hosts[i]?; guard (h.grp.isSome && (h.who E m).isNone && r.all (sigOk E w ·.2)); pure (feed E i co w (.rep m q r))
  | .net i s hs pf x co => if heardOk w hs pf then some (feed E i co w (.net s hs pf x)) else none
  | .mine par b wit => do
    let c ← w.chain par; let s ← N.ok c b wit; let d := b :: c
    guard (sigOk E w s && (w.chain (N.id b)).isNone && N.time b ≤ w.now + 7200 && w.chains.all (fun e => under (e.drop N.fin) c) &&
      (weight w.best < weight d || under (d.drop N.fin) w.best))
    pure (mine E w c b)
  | .pass i slow co => w.hosts[i]?.map (pass E w i · slow co)
def step (m : Move P) : Option (World P) := ((move E w m).filter fun w => w.snaps.all (bornOk E w)).map fun w => w.ring .live (w.hosts.all (liveOk E w))
def run (ms : List (Move P)) : Option (World P) := ms.foldlM (step E) {}
def Params (P : Prog N) : Bool := P.bound.1 + 2 * P.bound.1 / 3 + N.life / 5 < N.life && 16 ≤ P.bound.2
/-- calls lists calls that the run evaluates: a compiled program, no search (by inspection, not proved) -/
def Meets (P : Prog N) (calls : Env N → List (Move P) → List N.Call) (g : Game) : Prop :=
  ∀ E ms w, E.wf → ms.length < 2 ^ 32 → run E ms = some w → w.now < 2 ^ 32 → g ∈ w.alarm → N.clash (calls E ms)
def Passes (P : Prog N) (calls : Env N → List (Move P) → List N.Call) : Prop := Params P ∧ ∀ g, Meets P calls g
end LedgerRules.HushGames
