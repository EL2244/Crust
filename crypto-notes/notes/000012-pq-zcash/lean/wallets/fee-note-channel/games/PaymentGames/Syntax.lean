/-! Syntax of a payment protocol over an ideal shielded ledger.
    The code is generic in the word type; the games run it on free terms. -/
namespace Pay

/-- All that a protocol may do with words. Sizes are in bits. -/
class Box (W : Type) extends BEq W, Inhabited W where
  num    : Nat → W                      -- public or guessable integer, 64 bits
  num?   : W → Option Nat
  tup    : List W → W                   -- concatenation with visible boundaries
  tup?   : W → Option (List W)
  fix    : Nat → W → W                  -- w written in exactly n bytes (short integers, padded text)
  unfix  : W → W
  H      : String → List W → W          -- tagged hash, 256 bits; PRF = key as first argument
  cut    : Nat → W → W                  -- first b bits of XOF(w): short tags, buckets, fillers
  mask   : W → W → W                    -- key, m: m xor XOF(key); one use a key
  unmask : W → W → W
  prp    : W → W → W                    -- key, m: keyed permutation (tweak in the key); many uses a key
  unprp  : W → W → W
  enc    : W → W → W → W                -- key, ad, m: deterministic committing AEAD, +128 bits
  dec    : W → W → W → Option W
  ek     : W → W                        -- key seed
  isEk   : W → Bool                     -- well-formed public key
  ct     : W → W → W                    -- ek, coins; hides both (key-private)
  ss     : W → W → W                    -- ek, coins
  decap  : W → W → W                    -- key seed, c; implicit rejection
  vk     : W → W
  sig    : W → W → W
  vfy    : W → W → W → Bool             -- vk, m, sig
  cert?  : W → Option (W × W)           -- a path; gives (header hash, fact): true under a real header, anything under a fake one
  size   : W → Nat
export Box (num num? tup tup? fix unfix H cut mask unmask prp unprp enc dec ek isEk ct ss decap vk sig vfy cert? size)

/-- A table: public name, public arguments (epoch, range), built from the chain up to height `top`.
    Reserved: "#reg" registry (off chain); "#tx" first label => [height, tx]; "#hdr" height => hash;
    "#cm" note commitment => height; rows of "#tx", "#hdr" and "#cm" come with a membership path from a header;
    "#hist" [j] the closed set of epoch j, committed: presence and absence. -/
structure Db where
  name : String
  arg  : List Nat := []
  top  : Nat := 0
  deriving BEq, Repr, Hashable, Inhabited

inductive Query (W : Type) where
  | get (db : Db) (key : W)      -- ideal private read: the server sees db only
  | all (db : Db)                -- clear download of the whole table, rows tup [key, value]
  | clr (db : Db) (key : W)      -- clear keyed fetch: the server sees key
  | dig (db : Db)                -- the digest of the table as this server serves it (clear)
  | put (key val : W)            -- registry write: the registry sees both
/-- ok = false: visible failure. cert: a path, where the table gives one. -/
structure Ans (W : Type) where
  ok   : Bool := true
  rows : List W := []
  cert : Option W := none
  deriving Inhabited

/-- Programs. net = false: a device (seed, coins, no reads). `stop` is a visible refusal or failure. -/
inductive Prog (W : Type) (net : Bool) (α : Type) : Type where
  | ret   (a : α)
  | stop  (why : String)
  | coin  (k : W → Prog W net α)                              -- fresh 256 bits
  | small (V : Nat) (w : W) (k : Nat → Prog W net α)          -- w mod V; the games branch over it, weight 1/V
  | ask   (h : net = true) (qs : List (Query W)) (k : List (Ans W) → Prog W net α)   -- one round
  | dev   (h : net = true) (req : W) (k : Option W → Prog W net α)  -- device export, no press

def Prog.bind : Prog W n α → (α → Prog W n β) → Prog W n β
  | .ret a, f => f a
  | .stop s, _ => .stop s
  | .coin k, f => .coin fun w => (k w).bind f
  | .small V w k, f => .small V w fun i => (k i).bind f
  | .ask h q k, f => .ask h q fun a => (k a).bind f
  | .dev h r k, f => .dev h r fun a => (k a).bind f
instance : Monad (Prog W n) where
  pure := .ret
  bind := Prog.bind
abbrev Host (W α) := Prog W true α
abbrev Dev (W α) := Prog W false α
def coin : Prog W n W := .coin .ret
def small (V : Nat) (w : W) : Prog W n Nat := .small V w .ret
def pick (V : Nat) : Prog W n Nat := .coin fun c => .small V c .ret
def stop (s : String) : Prog W n α := .stop s
def need (b : Bool) (s : String) : Prog W n Unit := if b then .ret () else .stop s
def some! (o : Option α) (s : String) : Prog W n α := match o with | some a => .ret a | none => .stop s
def round (qs : List (Query W)) : Host W (List (Ans W)) := if qs.isEmpty then .ret [] else .ask rfl qs .ret
/-- a round that stops on any visible failure -/
def round! (qs : List (Query W)) : Host W (List (Ans W)) := do
  let a ← round qs
  need (a.all (·.ok)) "read failed"
  pure a
def dev (r : W) : Host W (Option W) := .dev rfl r .ret

structure Note (W : Type) where
  pk : W
  v : Nat
  psi : W
  rcm : W
  deriving BEq, Inhabited
/-- Witness of ownership. ak = vk (P.ask seed path), signed on a press; or ak = vk hot, signed by the host. -/
structure Owner (W : Type) where
  ak : W
  nk : W
  bl : W
  path : W
  hot : Option W := none
  deriving BEq, Inhabited
structure In (W : Type) where
  note : Note W
  own : Owner W
  th : W                              -- coin of the action's descriptor
  deriving BEq, Inhabited
/-- Signed hidden words. rho is the descriptor of a spend of this bundle or the word of ext, psi = H(rho, s). -/
structure Out (W : Type) where
  note : Note W
  rho : W
  s : W
  deriving BEq, Inhabited
/-- The signed part of a transaction, with openings: what a device is given. -/
structure Eff (W : Type) where
  ins   : List (In W)
  au    : Owner W                   -- the authority; it signs (the ak of every input)
  ext   : Option W := none          -- a public coin (spent once) worth vin
  vin   : Nat := 0
  vout  : Nat := 0
  outs  : List (Out W)
  fc    : Note W                    -- fee slot, v = w ≥ cap; psi is replaced by the last label
  cap   : Nat
  theta : W                         -- coin of the output descriptors
  al    : W                         -- coin of rk
  memo  : W
  win   : Option Nat := none        -- hidden last anchor epoch
  ord   : List Nat := []            -- signed order: place j holds action ord[j] of inputs ++ outputs ([]: that order)
  deriving BEq, Inhabited
/-- The unsigned part, chosen at each proof: anchor height and fee. -/
structure Uns where
  anchor : Nat
  fee : Nat
  deriving BEq, Inhabited
/-- A transaction as published. desc: the signed labels, one a cell.
    pairs: inputs, outputs. -/
structure PTx (W : Type) where
  desc : List W
  ext : Option W
  vin : Nat
  vout : Nat
  memo : W
  epoch : Nat                       -- of the anchor: public, unsigned
  pairs : List (W × W)
  fee : Nat
  chg : W
  deriving BEq, Inhabited
structure Block (W : Type) where
  ht : Nat
  hash : W
  txs : List (PTx W)
  deriving Inhabited
/-- What a host sees for free: headers of the branch that its server shows (true, stale, forked or fake).
    hdr[h] = hash at height h; epoch = h / E. birth: the user's birthday height.
    deep: the user asks for a restore that trusts no post. now: a loose clock in blocks, which no server sets. -/
structure View (W : Type) where
  E : Nat
  hdr : Array W
  birth : Nat := 0
  deep : Bool := false
  now : Nat := 0
  coins : List W := []              -- the wallet's own public coins spent on this branch (found from the seed)
def View.tip (v : View W) : Nat := v.hdr.size - 1
def View.epoch (v : View W) : Nat := v.tip / v.E

structure Credit (W : Type) where
  note : Note W
  own : Owner W
  ht : Nat
  addr : Option W                   -- fingerprint of the address paid; none: own output
  text : W
  deriving BEq, Inhabited
structure Sent (W : Type) where
  fp : W
  v : Nat
  text : W
  ht : Nat
  cm : Option W := none             -- given in requests to Tell
  deriving BEq, Inhabited
/-- got: notes credited; spent: those of them (by cm) known to be spent. -/
structure Record (W : Type) where
  got : List (Credit W) := []
  spent : List W := []
  sent : List (Sent W) := []
  deriving Inhabited
/-- str travels to the payer's host, fp to the payer's eyes, ev to the payee's device. -/
structure Addr (W : Type) where
  str : W
  fp : W
  ev : W
  deriving BEq, Inhabited
/-- A request. The environment picks payees (str, value, text) and inputs; to = [] is an own move.
    last: this copy's last record (advice). Send may add or change inputs; the games charge what that shows. -/
structure Req (W : Type) where
  to : List (W × Nat × W)
  ins : List (Credit W)
  ext : Option W := none
  vin : Nat := 0
  cap : Nat := 1
  last : Record W := {}
/-- One throw-away file: effects, evidence for the device, words for later proofs. -/
structure Draft (W : Type) where
  eff : Eff W
  ev : W
  aux : W
  deriving BEq, Inhabited
/-- What the user compares. All value not shown in `to`, vout or the fee must come back to the signer.
    date: an epoch that the user checks to within one. -/
structure Display (W : Type) where
  to : List (W × Nat)
  date : Option Nat := none
inductive Level | host | issue | inview | outview
  deriving BEq, Repr, Inhabited, Hashable

/-- A payment protocol. St is advice: any earlier state of any copy, or nil. -/
structure Proto (W : Type) [Box W] : Type 1 where
  name   : String
  L      : Nat := 0      -- the index of an anchor at height a is (a - L) / E (searched with E = 2 + L)
  St     : Type
  nil    : St
  boot   : St → St := id                                                        -- with ram: what a disk copy keeps; the default copies all of St
  key    : Level → W → W                                                        -- from the seed
  ask    : W → W → W                                                            -- seed, path: spend-authorising secret (devices only)
  hello  : W → View W → St → Host W (W × St) := fun _ _ s => pure (tup [], s)   -- payer's ask (default: a click)
  issue  : W → View W → W → St → Host W (Addr W × St)                           -- key .issue, hello
  send   : W → View W → Req W → St → Host W (Draft W × St)                      -- key .host
  prove  : W → View W → Draft W → Nat → St → Host W (Uns × St)                  -- first proof, re-proof; fee
  sync   : Level → W → View W → St → Host W (Record W × St)
  check  : W → Eff W → W → Dev W (Display W)     -- seed, effects, evidence
  shown  : W → W → Dev W W                       -- seed, Addr.ev: the fingerprint on the payee's device
  xport  : W → W → Dev W W := fun _ _ => stop "none"
  index  : Nat → Db → List (Block W) → List (W × W)  -- E, table, blocks to db.top (oldest first)
  cap    : Db → Nat := fun _ => 1                -- a read returns the first cap rows under the key
  width  : Db → Nat := fun _ => 4096             -- bytes a row; longer rows are not served
  regOk  : W → W → Bool := fun _ _ => true       -- admission test of an honest registry
  loc    : Db → Bool := fun _ => false           -- a row is a part of ONE bundle; cert on fact d nil0 rows binds no key, rank or absence
  loose  : Option (Nat → Db → List (Block W) → List (W × W)) := none  -- Index with every placement rule dropped that a row's own bytes do not show: a path proves these rows too
  tell   : W → View W → Sent W → St → Host W W := fun _ _ _ _ => stop "none"  -- key .outview: disclose one payment
  verify  : View W → W → Host W (W × Nat) := fun _ _ => stop "none"  -- keyless: (fp, value)
  lag    : Nat := 0      -- blocks after which intact and restored copies credit, and all copies see own outputs and spends
  depth  : Nat := lag    -- honest versions are anchored this many blocks below the tip shown (at most lag)
  named  : List String := []   -- leak items that the design claims beyond the base leak, as "item@who"
  names  : Nat := 128    -- lg of the names that a blind issuer draws from a period, at full size (at least 32)
  life   : Nat := 0      -- epochs after which an UNPAID address may be refused (0: never; else at least 4)
  tv     : Bool := false -- assumes a true-or-void read box: a lie in a table voids every read of it, whatever the key
  flight : Nat := 2      -- payments in flight a payee that never wait (at least 2)

/-- A design is a protocol for every word type. -/
abbrev Design := (W : Type) → [Box W] → Proto W

end Pay
