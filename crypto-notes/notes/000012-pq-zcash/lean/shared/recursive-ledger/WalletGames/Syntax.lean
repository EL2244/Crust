/-! Wallet games: the interface. Net is the node and the truth; Prog is what is tested. -/
namespace LedgerRules.HushGames
/-- address fingerprint (pool or lane), value, text -/
abbrev To (I : Type) := I × Nat × List I
/-- a payment as meant, or as the pages read. src: avk; out: value withdrawn from the pool; cap: all fees; till: last height -/
structure Pay (I : Type) where
  (src : I) (to : List (To I)) (out : Int) (cap till : Nat)
  strs : List (List I) := []      -- address strings handed to the host; on no page
  name : List I := []             -- on pages only: names the inputs; members compare it
  lab : Option (Bool × I) := none -- on pages only: a single's index, or the name on her roster copy
  total : Option Nat := none      -- all value spent; an act that pays nobody names it
  deriving DecidableEq
/-- lane: spend lane coins; long: a long approval; via: V delegate -/
inductive Act (I : Type) | pay (x : Pay I) (lane long : Bool) (via : Option Nat) | addr (src : I) (j : Nat) | serv (s : Nat)
  deriving DecidableEq
/-- what the pages say. rest: all else that the press covers (unshown actions, gifts, shares, other accounts' keys) -/
inductive Scr (I : Type) | pay (x : Pay I) (rest : Nat) | addr (src fp : I) (str : List I) (lab : Bool × I) | one (i : Nat) (avk : I) | view (avk : I) | part (label : I) | enrol (label avk : I) (t n : Nat)
  deriving DecidableEq
/-- kind 0: note; else lane coin -/
structure Item (I : Type) where
  (id : I) (to : To I) (kind : Nat)
  deriving DecidableEq
abbrev Sigs (I : Type) := List (I × I)
/-- Chains are newest first; height = length below. -/
structure Net : Type 1 where
  (I Blk Wit Hdr Tx Form Key Ro Pages Pf Ask Call : Type)
  [dI : DecidableEq I] [dH : DecidableEq Hdr] [dK : DecidableEq Key] [dP : DecidableEq Pf] [dR : DecidableEq Ro]
  (gen : I) (id : Blk → I) (hdr : Blk → Hdr) (time work : Blk → Nat) (atom : I → Bool)   -- atom: may be a seed
  ok : List Blk → Blk → Wit → Option (Sigs I)      -- the node accepts and the witnesses hold, given these signatures
  row : Nat → Nat                                   -- branch at a height
  (txs : Blk → List Tx) (txid : Tx → I) (pub : Tx → Int)
  made : Key → List Blk → Blk → Tx → List (Item I)  -- the stateless reader
  hit : Key → List Blk → Blk → Tx → Item I → Bool
  (one : I → Nat → Key) (many : Ro → Key) (avk : Key → I) (accts : Nat) (nm : Nat → I)
  (fpOf : List I → I) (owns : Key → List I → Bool) (cur : Nat → List I → Bool)  -- of an address string; cur: issued at this height
  can : Key → List Blk → List (Item I × Nat) → Pay I → Bool → Bool   -- these inputs (with births) pay for x, fee included; lane
  (ripe : Item I → Nat → Nat → Bool) (fits : I → Nat → Nat → Bool) (fixed : Bool)  -- born, length; label, t, n; plans fix the quorum
  mine : I → List I → I → Bool                      -- seed, labels: vk is its signing key
  mac : I → List I → I                              -- the device's tag
  secret : I → List I → List I                      -- seed, labels: words that never leave
  view : Key → List I                               -- leave a device on key pages only
  read : Pages → Option (Scr I)                     -- page by page
  (tx : Form → Tx) (takes : List Blk → Form → Option (Sigs I)) (fee : Form → Nat)  -- takes: relayed, and valid in the next block
  (full : Blk → Bool) (top : Form → Nat) (salt : Form → List (I × I))   -- highest fee class; proof coin, statement
  (count shape : Form → List Nat) (coins spends : Form → List I)  -- count: actions, lane units; shape: fee, anchor, expiry, sizes; coins: all but input tags
  holds : List (List Blk) → Pf → Bool               -- proof box
  clash : List Call → Prop                          -- two hash calls collide, a KEM call fails
  (lists : Ask → List I) (size : Ask → List Nat) (shows : Blk → I → Bool)
  (fin life maxIn gap pace : Nat)         -- reorg depth, least life, inputs, sleep (s), passes a block
attribute [instance] Net.dI Net.dH Net.dK Net.dP Net.dR
variable (N : Net)
/-- a host serves one seed's accounts, or one group (label, t, n) -/
structure Cfg where
  (grp : Option (N.I × Nat × Nat)) (born upto me : Nat)      -- me: own place; upto: first length this software does not know, 0 none
inductive In (Msg Req Rep : Type)
  | act (id : Nat) (a : Act N.I) (again : Bool) (hand : List Nat) | drop (id : Nat) | look | stale      -- again: may repeat an earlier act; hand: places on, if N.fixed; stale: 'go on with this old tip'
  | rep (m : Nat) (q : Req) (r : Option (Rep × Sigs N.I))                                       -- device at place m; none: refused
  | net (s : Nat) (hs : List N.Hdr) (pf : List N.Pf) (x : Msg)                        -- any peer; hs mined, pf true
  | tick
inductive Fate | open | paid | dead deriving DecidableEq
inductive Out (Get Req Job : Type)
  | get (s : Nat) (x : Get) | send (s : Nat) (f : N.Form) | ask (m id : Nat) (q : Req) | job (d : Nat) (x : Job) | serv (s : Nat) (x : N.Ask)
  | show (tip : N.I) (held : List (N.I × List (N.I × Nat))) (sent : List N.I) (acts : List (Nat × Fate)) (lines : List (N.I × List (To N.I)))  -- avk, items; own spends mined; lines of both
  | keep (r : N.Ro) | say (why : Nat)                                                 -- say: refusal or question, 0 'old tip'
/-- The program with its prover and engine. A step saves, then sends. -/
structure Prog : Type 1 where
  (St File Adv Msg Get Req Rep Job : Type)
  [dG : DecidableEq Get] [dM : DecidableEq Msg]
  boot : Cfg N → List File → Adv → Option (N.Ro × Bool) → St × List (Out N Get Req Job)  -- keyed files, advice, roster (true: own copy; false: a member's)
  step : St → Nat → N.I → In N Msg Req Rep → St × List (Out N Get Req Job)               -- clock (s), coin
  (disk : St → List File × Adv) (adv0 : Adv)
  tip : St → N.I
  dev : N.I → Req → N.I → Option (N.Pages × Rep × Sigs N.I)                         -- seed, request, coin
  (about : Req → N.I) (ins : Req → List N.I) (ros : Req → Option N.Ro)              -- txid pressed, its inputs; roster enrolled
  (tags : Req → List (List N.I × N.I)) (reqW : Req → List N.I) (repW gave : Rep → List N.I) (jobTx : Job → N.I)
  serve : List N.Blk → Get → List N.Hdr × List N.Pf × Msg                           -- the honest server
  news : List N.Blk → List N.Hdr × Msg
  bound : Nat × Nat                                                                 -- (a, b): a fair blocks to act, b blocks read in one
attribute [instance] Prog.dG Prog.dM
end LedgerRules.HushGames
