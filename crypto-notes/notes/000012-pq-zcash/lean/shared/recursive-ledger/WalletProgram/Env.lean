import HostLayer.HostCore
import HostLayer.AccountEnrolment
/-! The one wallet program: types. Env holds the protocol's pure functions; all control is in the program. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore
/-- a plan file; any value may come from a disk -/
structure File (I P G Wi : Type) where
  (rid aid : I) (plan : P)                    -- aid: the act; a retry has the same
  sigs : List (Nat × G) := []                 -- tested answers, by place
  (fee : Nat := 0) (first : Option Nat := none)
  last : Option (Wi × Nat × I) := none        -- form out: bytes, anchor length, block id there
  (sent : Nat) (deleg : Bool) (stop nay : Bool := false) (node : Nat := 0)
  kept : List ByteArray := []                 -- anchor-free proofs
inductive Try | wait | resend | bump (fee : Nat) | stop
structure Env : Type 1 where
  (I B K N P A F Act : Type)                  -- word, block as kept, keys of all accounts, note or lane coin, plan with evidence, oracles and advice, form, what the user means
  (G Wi Hx Raw Ro Cd Pt Rq Sh J X Rd : Type)  -- member's answer, wire form, header, block bytes, roster, card, leaf or share, press request, address request, delegate's job, side state, round
  [dI : DecidableEq I]
  (gen : I) (hash : String → List I → I) (num : I → Nat) (saltOf : K → I → I)
  (tag : K → I) (scan : K → B → List N) (nid : N → I) (hit : K → B → N → Bool) (txids : B → List I)
  (ins : P → List I) (txid : P → I) (till : P → Nat) (lives : P → Nat → Bool) (may : P → Option Nat → Nat → Nat → Bool)
  -- blocks
  (hd : Hx → I × I × I × Nat)                 -- id, parent, anchor, time
  (work : A → Hx → Bool) (read : Hx → Raw → List B → Option B) (units : B → Nat) (known : Nat → Bool)      -- known: this software knows the branch at that length
  (stream : Bool) (thin : K → List N → B → B)
  -- plans
  (ok : Act → Nat → N → Nat → Bool) (fits : Act → Nat → List (N × Nat) → Bool) (count : Act → Nat) (aid : Act → I) (again deleg : Act → Bool)      -- length, note, born
  key : Act → Nat → List (N × Nat) → N × Nat → Option Nat      -- order among all held; none: by coin
  (ready parked : A → K → List B → N → Nat → Bool)
  build : A → K → List B → Act → List N → List Nat → I → Option P  -- places at hand
  same : P → Act → Act                        -- the act again, on the inputs of this plan
  redo : P → Nat → Option Act                 -- a lane payment at a higher fee or on a new branch: a new act on the same coins
  prove : A → K → List B → P → List (Nat × G) → Nat → Nat → Option F  -- fee, anchor length
  (anc : F → I) (is : Wi → F → Bool) (job : A → F → P → I → J)
  (fee0 : A → K → List B → P → Nat → Nat) (retry : P → Nat → List Nat → Nat → Nat → Nat → Try)      -- fee, units of the last 8 blocks, length, sent, anchor
  (aim : Nat → P → Option (Nat × Bool) → Nat) (leave : Nat → P → Option (Nat × Bool) → Nat → Bool)
  (due : Nat → Nat → Nat → Nat) (via : Nat → Nat → Nat) (fin wait slack gap : Nat)      -- start, ready, coin; last node, coin
  -- devices
  (n accts me : Nat)                             -- members (1: single), accounts, the link of the user's own device
  (ros1 : List Pt → Option Ro) (ros2 : Ro → List Pt → Ro) (t : Ro → Nat) (fit : Ro → Cd → Bool) (keysR : Ro → K) (keys1 : List Cd → Option K)
  (place : Cd → Nat) (acct : P → Nat) (src : Act → Nat) (cdAcct : Cd → Nat) (need : K → P → Nat)
  quorum : P → Option (List Nat)              -- some: the plan fixes the signers' places
  (rounds : P → Bool) (round : A → K → P → I → Rd)      -- RAM only; answers of a lost round count once closed (kept)
  (req : A → K → P → Rd → Cd → Rq) (good : A → K → P → Rd → Cd → G → Bool)
  addr : K → Nat → I → Nat → I → Option (Nat × Sh)    -- length, tip, the user's choice, coin: account, request
  -- advice makers with a voice (cache, own files): they see the View, never write it; Bool: the tip is fresh; "" is the local port
  (x0 : X) (side : A → K → X → Bool → List B → List (N × Nat × Nat) → Option (String × ByteArray) → I → X × List (String × ByteArray))
  lend : N → Bool      -- may go to a delegate
  eqv : P → Act → Bool      -- the plan pays this act
  kin : P → Act → Bool      -- a payee in common
attribute [instance] Env.dI
variable (E : Env)
abbrev Env.Q := File E.I E.P E.G E.Wi
@[reducible] def Env.sys : Sys where
  I := E.I; B := E.B; K := E.K; N := E.N; Q := E.Q; A := E.A; F := E.F; C := E.I; R := E.Act × List E.N × List Nat
  gen := E.gen; tag := E.tag; scan := E.scan; nid := E.nid; hit := E.hit; txids := E.txids; coins _ := []
  rid q := E.hash "rid" [q.rid, E.txid q.plan]; ins q := E.ins q.plan; txid q := some (E.txid q.plan); coin _ := 0; till q := E.till q.plan
  lives q := E.lives q.plan; may q := E.may q.plan q.first; rins r := r.2.1.map E.nid
  build a k ch r co := (E.build a k ch r.1 r.2.1 r.2.2 co).map fun p => { rid := E.hash "file" [co, E.txid p], aid := E.aid r.1, plan := p, sent := ch.length, deleg := E.deleg r.1 && r.2.1.all E.lend }
  prove a k ch q an _ := E.prove a k ch q.plan q.sigs q.fee an; anc := E.anc
abbrev Disk := View E.sys × List E.Q × Nat      -- the longest length held
/-- now, arr: ms of the host's clock, at handling and at arrival; co: a coin, which may repeat -/
structure Ctx where (now arr : Nat) (co : E.I) (a : E.A)
inductive Why | plan | press | oldTip | doubt | redo | update deriving DecidableEq
inductive User | pay (x : E.Act) | go (w : Why) (i : E.I) | drop (i : E.I) | issue (c : Nat) | look | rescan | found | opt (b : ByteArray) | server (s : String) | lost (m : Nat)
inductive In
  | user (u : User E)
  | part (m : Nat) (second : Bool) (x : E.Pt) | card (m : Nat) (c : E.Cd) | pressed (m : Nat) (rid : E.I) (g : Option E.G)  -- device m
  | tip (who : String) | blocks (f : Nat) (bs : List (E.Hx × E.Raw)) (top : Nat) | proved (j : E.I) (b : ByteArray) | aux (who : String) (b : ByteArray)  -- any peer
  | feed (f : Nat) (h : E.Hx) (b : E.Raw) (last : Bool)                        -- the streaming engine
  | made (j : E.I) (w : Option E.Wi) (kept : List ByteArray)                   -- the own prover: closed and checked
  | wake
/-- ask: file (plan, press, redo), tip (oldTip, update), act (doubt) -/
inductive Out
  | ones | leaf (m : Nat) | share (m : Nat) (r : E.Ro) | enrol (m : Nat) (r : E.Ro) | shw (m : Nat) (c : E.Cd) (x : E.Sh) | press (m : Nat) (rid : E.I) (x : E.Rq) (lead : Bool)
  | sync (s : String) (ids : Array E.I) | pack (node : Nat) (w : E.Wi) (q : E.Q) (time : Nat) | job (j : E.I) (x : E.J) | aux (who : String) (b : ByteArray)
  | make (j : E.I) (q : E.Q) (an : Nat) (f : E.F) (lane0 : Option ByteArray) (rd : Option E.Rd)
  | bal (l : Nat) (v : Option (View E.sys)) (pend : List E.Q) | ask (w : Why) (i : E.I) | planned (x : E.Act) (ins : List E.N) (co : E.I) (q : E.Q)
  | roster (r : E.Ro) | save | timer (t : Nat) | note (s : String)
structure Held where (q : E.Q) (m : Made E.sys) (t0 : Nat) (out : Bool) (z : Nat) (w : Option (E.Wi × Nat) := none)      -- out: with the delegate; t0, z: start and coin, fixed at the trigger; w: bytes and due time, once proved
structure State where
  load : E.K → Option (Disk E)                -- MAC test and decoding of the bytes read at boot
  en : En E.Ro
  (parts : List ((Nat × Bool) × E.Pt) := []) (cards : List (Nat × E.Cd) := [])
  (core : Option (St E.sys) := none) (pend : List E.Q := [])
  (asked tried : List (E.I × Nat) := [])      -- file, member: open, ever
  rds : List (E.I × E.Rd) := []
  held : List (E.I × Held E) := []            -- by job id
  (ok sure seen top beat : Nat := 0) (synced : Bool := true) (found : Bool := false) (sureOf : List E.I := []) (srv : String := "s") (told once : List E.I := []) (x : E.X)
/-- the device: seed only. pages are all that the user reads -/
structure Dev : Type 1 where
  (Sd Pg : Type)
  (one : Sd → Nat → Option (Pg × E.Cd)) (leaf : Sd → Option (Pg × E.Pt)) (share : Sd → E.Ro → Option (Pg × E.Pt)) (enrol : Sd → E.Ro → Option (Pg × E.Cd))
  (shw : Sd → E.Cd → E.Sh → Option Pg) (press : Sd → E.Rq → E.I → Option (Pg × E.G))
  means : E.Act → Pg → Bool                   -- the user's test of all pages against the act
/-- a signature leaves only on pages that one of the acts means, and uses it up -/
def Dev.reply {E} (D : Dev E) (sd : D.Sd) (acts : List E.Act) (x : E.Rq) (co : E.I) : Option (E.G × List E.Act) :=
  ((D.press sd x co).filter fun y => acts.any (D.means · y.1)).map fun y => (y.2, acts.eraseP (D.means · y.1))
end LedgerRules.ConsentProgram
