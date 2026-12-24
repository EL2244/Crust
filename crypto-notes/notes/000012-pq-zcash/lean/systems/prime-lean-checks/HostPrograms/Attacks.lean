import HostPrograms.CheckedPressDemo
import HostPrograms.ArchiveHost
import LedgerSpec.BrokenVariants
/-! The attacks on the broken variants, at 4 blocks an epoch. They are written on the honest hosts; Proofs/BrokenRuns.lean swaps in the broken rule and the
cheating parts below. Nothing here is trusted: the kernel tests what the attacks return. -/
namespace PrimeDesign.KernelDemo
def cx : Cfg := { Cfg.toy with X := true }
abbrev Past := List Str × Dag (histFile cx)
abbrev Loot := List Str × Dag (histFile cx) × Named
def wait (s : Past) (n : Nat) : Past := (s.1 ++ .replicate n [0], s.2)
/-- Prove o at the tip, and mine it n blocks later. -/
def put (s : Past) (o : Order) (n := 0) : Pg Past := do
  let y ← pay0 cx (hostFile cx) ser (← validate cx _ all s.1) o; pure (s.1 ++ .replicate n [0] ++ [y.2 []], glue s.2 y.1)
def thief : Acct := (seed 9).acct
def alice : Acct := (seed 1).acct
def fee (v e : Nat) (i : W) : Item := item .fee ⟨0, v, 0, i⟩ e (some 1) i
def keys : List (Nat × Str) := (1, [1]) :: [1, 2].map fun i => (0, (seed i).key.1)
/-- The thief pays 40 to address 0 of a, in block 1. -/
def start (a : Acct) : Pg (Past × Held) := do
  let q ← a.addr 0; let o ← ord thief [item .out ⟨q.2.2, 40, 0, 1⟩ 0 none 1, fee 5 99 2] [⟨11, 45, 1, [9]⟩] (-45)
  pure (← put ([[0]], []) o, ⟨← note o, q.1, q.2.1, 0⟩)
def spend (a : Acct) (n : Held) (i : W) (e := 99) : Pg Order := ord a [item .spend n.o 0 (some 0) i, fee 40 e (i + 1)] [] 0
def loot (s : Past) (a : Acct) (n : Held) (ps : List (Seed × Bool × Group × Eff × List Act × List Far) := []) : Loot := (s.1, s.2, ⟨ps, keys, [(a, 0)], [n]⟩)
def bare (s : Past) : Loot := (s.1, s.2, ⟨[], [], [], []⟩)
/-- 50 leaves the pool for an output of value v. -/
def drain (v : Nat) : Pg Loot := do pure (bare (← put ([[0]], []) (← ord thief [item .out ⟨7, v, 0, 1⟩ 0 none 1, fee 5 99 2] [] 50 [(3, 50)])))
def aBalance : Pg Loot := drain 1
def aRange : Pg Loot := drain (2 ^ 72 - 55)
def big : Nat := 2 ^ 72
/-- A note that was never made is spent. -/
def aLift : Pg Loot := do pure (bare (← put ([[0]], []) (← ord thief [item .spend ⟨0, 40, 77, 1⟩ 0 (some 0) 1, fee 5 99 2] [] 35 [(3, 35)])))
def liftHost (c : Cfg) : HHost (histFile c) := { hostFile c with
  born := fun _ _ cm _ => do pure (.born 0 (← BuilderHist.pth c cm 0 (fill c [cm]) 0 []))
  lift := fun _ s e _ b => node c (fun _ _ => pure (.lift (.born (FileHist.tip s.seen e) ⟨[], 0, [], 0, []⟩))) b .nil }
/-- One note, spent after m empty blocks, and again after n more; the second spend waits k blocks. -/
def double (m n k : Nat) : Pg Loot := do
  let x ← start thief; let s ← put (wait x.1 m) (← spend thief x.2 5); pure (loot (← put (wait s n) (← spend thief x.2 7) k) thief x.2)
def aWindow : Pg Loot := double 0 0 0
def aHalf : Pg Loot := double 0 0 1
def aOld : Pg Loot := double 0 6 0
def aMeet : Pg Loot := double 3 7 0
def gapHost (c : Cfg) : HHost (histFile c) := { hostFile c with
  absent := fun B s _ x e => ⟨.nil, fun _ => FileHist.gapW s.seen ((BuilderHist.eps c B e).flatMap (·.2)) (fun g => g.1 ≤ swap x ∧ swap x < g.2) e⟩ }
section
variable (c : Cfg) {Hi : Hist} (K : HHost Hi) (B : List (List (W × List W))) (s : Hi.St) (R : W → Nat → W) (l : Ln)
/-- Some other word is shown absent. Epoch e0 + 1 is skipped. -/
def clearOther (e : Nat) : Bld Hi := do
  let x ← h .prf [num e]; let q := K.absent B s (R x e) x e
  fix c .bind (node c (fun a _ => do pure (.clearOpen (← q.w a) x)) q.b .nil) (secret c l)
def agedSkip (n : Nat) : Bld Hi := if n = 2 then fix c .liveExtend (aged c K B s R l 0) (clearOne c K B s R l (l.e0 + 2)) else aged c K B s R l n
/-- The count starts at the number of signatures at hand. The note is opened on Alice's ak. -/
def authsFew (a : Acct) (z : Pol) (ls : List Ln) (b : Bld Hi) (next _left : Nat) (sg : List (Nat × Str)) : Bld Hi := auths c a z ls b next sg.length sg
def secretAlice : Bld Hi := do fix c (.noteStart l.it.o.v l.it.o.psi l.it.o.rcm (← alice.addr 0).1 l.nk) .nil .nil
end
/-- The planner keeps a foreign pk on a spend, or on an output. -/
def fixFee (G : Group) (y : Item) : Pg Item := if y.role = .fee then G.fix y else pure y
def linkAny (G : Group) (y : Item) : Pg Link := match y.role with
  | .spend => do pure (false, ← Act.rk ⟨true, y.o, y.theta, (← G.acct.addr 0).1⟩) | .out => G.link { y with own := none } | .fee => G.link y
/-- A note of a is spent under account b, with signatures at the places ks, and no press. -/
def rob (a b : Acct) (ks : List Nat) : Pg Loot := do
  let x ← start a; let o ← spend b x.2 5; pure (loot (← put x.1 { o with gs := o.gs.map fun g => (g.1, ks.map (·, [])) }) a x.2)
def aSig : Pg Loot := rob alice alice [0]
def aQuorum : Pg Loot := rob two two [1]
def aOrder : Pg Loot := rob two two [1, 1]
def aKey : Pg Loot := rob alice thief [0]
/-- Alice approves; the host takes a fee of 30 under a cap of 3, or proves two epochs past the bound. -/
def aCap : Pg Loot := do let x ← start alice; let o ← spend alice x.2 5; pure (loot (← put x.1 { o with fee := 30 }) alice x.2 (pr 1 o))
def aDate : Pg Loot := do let x ← start alice; let o ← spend alice x.2 5 0; pure (loot (← put (wait x.1 7) o) alice x.2 (pr 1 o))
/-- Alice's deposit is mined again two epochs later. Her deposit goes to a foreign pk that is called her own. -/
def aIds : Pg Loot := do
  let o ← ord alice [item .out ⟨7, 40, 0, 1⟩ 0 none 1, fee 5 99 2] [⟨11, 45, 1, [1]⟩] (-45); let s ← put (wait (← put ([[0]], []) o) 7) o
  pure (s.1, s.2, ⟨pr 1 o, keys, [], []⟩)
def aOwn : Pg Loot := do
  let o ← ord alice [item .out ⟨7, 40, 0, 1⟩ 0 (some 2) 1, fee 5 99 2] [⟨11, 45, 1, [1]⟩] (-45); let s ← put ([[0]], []) o
  pure (s.1, s.2, ⟨pr 1 o, keys, [], []⟩)
/-- A coin that was never made, or one of 10 stated as 45, enters the pool. -/
def ten (ht : Nat) : Nat := if ht = 0 then 10 else 0
def aHeld : Pg Loot := do pure (bare (← start thief).1)
def aAmount : Pg Loot := do
  let x : Eff := ⟨[⟨← h .id [2, 0], 10, 1, [9]⟩], [(← owner (1, [9]), 10)], [], 0, false, 0, [], 0, []⟩
  let o ← ord thief [item .out ⟨7, 40, 0, 1⟩ 0 none 1, fee 5 99 2] [⟨← h .id [1, ← x.txid, 0], 45, 1, [9]⟩] (-45)
  pure (bare (← put ([ser ⟨⟨x, [], 0, 0⟩, [[]], none⟩], []) o))
/-- Through the default device: only 50 of a coin of 100 enters the pool; two coins pay one line; the change has another rcm than the memo gives. -/
abbrev Con := List Str × Dag (histFile cx) × List Ask × List Held
def line5 (r : W) : Pg Payee := do let q ← page kem two 5; pure ⟨5, q.2.1, q.2.2.1, r, r + 1, 30, 8⟩
def coin (i : W) : Pg TIn := do let k ← tkey dev (← load dev).2 0; pure ⟨i, 100, k.1, k.2⟩
def aFee : Pg Con := do
  let p ← plan (← load dev).2 [] [← coin 11] [← line5 6] 10 (-50); let s ← put ([[0]], []) p.2; pure (s.1, s.2, [p.1], [])
def aName : Pg Con := do
  let a := (← load dev).2; let p ← plan a [] [← coin 11] [← line5 6] 60 (-100); let q ← plan a [] [← coin 12] [← line5 16] 55 (-95)
  let s ← put (← put ([[0]], []) p.2) q.2; pure (s.1, s.2, [p.1, q.1], [])
def aLost : Pg Con := do
  let a := (← load dev).2; let p ← plan a [] [← coin 11] [] 90 (-100); let s ← put ([[0]], []) p.2; let n ← change p.2; let q ← a.addr (n.own.getD 0)
  pure (s.1, s.2, [p.1], [⟨n.o, q.1, q.2.1, 0⟩])
def recordOther (a : Acct) (x : Eff) (t : Nat) : Pg Note := do pure { ← record a x t with rcm := num (99 + t) }
/-! The tests. -/
variable (c : Cfg) (Hi : Hist)
def done (r : Res) (safe : List (Nat × Str)) : Harm → Bool
  | .inflates => r.ch.pool < 0
  | .twice => ∃ x ∈ r.looks, 1 < ((r.ch.bodies.flatMap (·.2.pairs)).filter fun p => p.1 ∈ x.nfs ∨ p.2 ∈ x.nfs).length
  | .steals => ∃ x ∈ r.looks, ∃ y ∈ r.pks, y.2 = x.o.pk ∧ (y.1.ks.filter fun k => (y.1.alg, k.1) ∉ safe).length < y.1.t ∧ 0 < x.o.v ∧
      ∃ b ∈ r.ch.bodies, x.hit b.2 ∧ ∀ p ∈ r.shown, p.grp.acct ≠ y.1
  | .replays => ∃ p ∈ r.shown, p.eff.rks ≠ [] ∧ 1 < (r.ch.all.filter (·.2.eff = p.eff)).length
  | .overcharges => ∃ p ∈ r.shown, ∃ b ∈ r.ch.bodies, ∃ x ∈ p.words.zip p.grp.items, x.1 = (true, b.2.eff.fcw) ∧ x.2.fm < b.2.fee
  | .late => ∃ p ∈ r.shown, ∃ b ∈ r.ch.bodies, ∃ x ∈ p.words.zip p.grp.items, x.1 = (true, b.2.eff.fcw) ∧ x.2.em + 1 < c.ep b.1
  | .diverts => ∃ p ∈ r.shown, (∃ b ∈ r.ch.bodies, b.2.eff = p.eff) ∧ ∃ y ∈ p.grp.items, 0 < y.o.v ∧
      y.own.any fun j => (go (p.grp.acct.addr j)).1.map (·.2.2) ≠ some y.o.pk
def loses (R : Rules Hi) (k : Harm) (d : List Str × Dag Hi × Named) : Bool := meets (worldBy c Hi R all d.1 d.2.1 d.2.2) fun r L =>
  clean L r d.2.2.safe ∧ r.owed ⊆ r.got ∧ done c r d.2.2.safe k
def mints (tk : Take) (d : List Str × Dag Hi × Named) : Bool := meets (world c Hi all d.1 d.2.1 d.2.2) fun r L => meets (coinsBy tk ten d.1) fun s M =>
  tidy (L ++ M) ∧ r.owed ⊆ r.got ∧ d.2.2.safe = [] ∧ (((List.range r.ch.len).map ten).sum : Nat) < ((s.1.map (·.2.2)).sum : Nat) + r.ch.pool
def told (r : Res) (as : List Ask) (ss : List (Shown × Screen)) : Lie → Bool
  | .fee => ∃ z ∈ as.zip ss, ∃ b ∈ r.ch.all, z.1.x = b.2.eff ∧ z.2.2.away < b.2.surplus
  | .name => ∃ y ∈ ss, ∃ z ∈ ss, y.2.name = z.2.name ∧ 1 < (r.ch.all.filter fun b => (go b.2.eff.txid).1 ∈ [some y.2.tx, some z.2.tx]).length
  | .lost => ∃ z ∈ as.zip ss, ∃ b ∈ r.ch.all, r.ch.bodies = [b] ∧ z.1.x = b.2.eff ∧ z.2.2.paid = [] ∧ ∃ x ∈ r.looks, x.filed c r ∧ 0 < x.o.v ∧
      (go (scan kem z.2.1.grp.acct b.2 (c.ep b.1))).1.all (x.o ∉ ·)
def fools (ck : Check) (k : Lie) (d : List Str × Dag Hi × List Ask × List Held) : Bool := meets (d.2.2.1.mapM (ck kem c)) fun ss M =>
  let N := { named (ss.map (·.1)) with held := d.2.2.2 }; meets (world c Hi all d.1 d.2.1 N) fun r L =>
  clean (L ++ M) r N.safe ∧ r.owed ⊆ r.got ∧ ss.map (·.1) ⊆ r.shown ∧ told c r d.2.2.1 ss k
end PrimeDesign.KernelDemo
