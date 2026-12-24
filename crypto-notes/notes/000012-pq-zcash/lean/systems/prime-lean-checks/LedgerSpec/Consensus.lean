import LedgerSpec.HistoryDemands
import LedgerSpec.KeysNotes
/-! Wire, ids and consensus. -/
namespace PrimeDesign
/-- A transparent input: its id, and amount and key of the coin (that these are the coin's is outside; a coinbase is such an input). -/
structure TIn where (id : W) (amt alg : Nat) (key : Str) deriving DecidableEq
/-- Effecting data: transparent inputs and outputs (payee, amount), all else outside the bundle as bytes, expiry, then the bundle's if on. -/
structure Eff where (ins : List TIn) (outs : List (W × Nat)) (rest : Str) (exp : Nat) (on : Bool) (vb : Int) (rks : List W) (fcw : W) (memo : Str)
  deriving DecidableEq
def Eff.bundle (x : Eff) : Pg W := if x.on then do h .bundle [← h .acts x.rks, .ofInt 256 x.vb, x.fcw, ← h .memo (pack x.memo)] else h .bundle []
/-- One formula for all heights; it binds no pair, fee or change word. Single spending rests on it. -/
def Eff.txid (x : Eff) : Pg W := do
  need (x.vb.natAbs ≤ MAX ∧ (x.rks = [] → x.vb = 0) ∧ (∀ i ∈ x.ins, i.amt ≤ MAX ∧ i.alg < 256) ∧ (∀ o ∈ x.outs, o.2 ≤ MAX) ∧
    (x.on = false → x.rks = [] ∧ x.fcw = 0 ∧ x.memo = []) ∧ x.exp < 2 ^ 32)
  h .txid [← h .tin (x.ins.map (·.id)), ← h .tout (x.outs.flatMap fun o => [o.1, num o.2]), ← h .rest (pack x.rest), ← x.bundle, num x.exp]
/-- The sighash binds what the txid binds, and amount and owner of each input. -/
def Eff.m (x : Eff) : Pg W := do h .sigh ((← x.txid) :: (← x.ins.mapM fun i => do h .own [num i.amt, num i.alg, ← h .kd (pack i.key)]))
structure Body where (eff : Eff) (pairs : List (W × W)) (fee : Nat) (chg : W) deriving DecidableEq
structure StampPart where (anchor cT : W) (guests : List W) (proof : Str)
/-- A transaction; with no bundle, pairs, fee and chg are empty. -/
structure Tx where (body : Body) (sigs : List Str) (stamp : Option StampPart)
def Body.words (b : Body) : List W := b.chg :: b.pairs.flatMap fun p => [p.1, p.2]
/-- The roots f, aF, d (pair ascending), a of one bundle at anchor epoch e, and its word. -/
def Body.roots (b : Body) (e : Nat) : Pg (List W) := do
  let m ← b.eff.m; let t ← b.eff.txid
  let d ← (b.eff.rks.zip b.pairs).mapM fun x => dRoot x.1 t (asc x.2)
  let a ← b.eff.rks.mapM fun r => aRoot m (false, r)
  pure ((← fRoot b.eff.fcw b.fee b.chg b.eff.vb e t) :: (← aRoot m (true, b.eff.fcw)) :: d ++ a)
def Body.word (c : Cfg) (e : Nat) (b : Body) : Pg W := do h .wd [← name c .act (sorted (← b.roots e))]

abbrev Rd := StateT Str Option
def bytes (n : Nat) : Rd Str := fun s => let x := s.take n; if x.length = n then some (x, s.drop n) else none
def nat (n : Nat) : Rd Nat := val <$> bytes n
/-- First byte on top, so that < on words is the bytewise order. -/
def word : Rd W := (num <| val ·.reverse) <$> bytes 32
def many {α : Type} (f : Rd α) : Nat → Rd (List α) | 0 => pure [] | n + 1 => do let x ← f; pure (x :: (← many f n))
/-- The compact size encoding, shortest form, below 2^32. -/
def size : Rd Nat := do
  let b ← nat 1; let n ← nat (if b < 253 then 0 else if b = 253 then 2 else 4)
  if b < 253 then pure b else if b = 253 ∧ 253 ≤ n ∨ b = 254 ∧ 65536 ≤ n then pure n else failure
def blob : Rd Str := size >>= bytes
def readTx : Rd Tx := do
  let ins ← size >>= many do pure ((⟨← word, ← nat 8, ← nat 1, ← blob⟩ : TIn), ← blob)
  let e := Eff.mk (ins.map (·.1)) (← size >>= many do pure (← word, ← nat 8)) (← blob) (← nat 4)
  let s ← nat 1
  if s = 0 then pure ⟨⟨e false 0 [] 0 [], [], 0, 0⟩, ins.map (·.2), none⟩ else
  let vb ← nat 8; let rks ← size >>= many word
  let b : Body := ⟨e true (Int.bmod vb (2 ^ 64)) rks (← word) (← blob), ← many (do pure (← word, ← word)) rks.length, ← nat 8, ← word⟩
  if s = 2 then pure ⟨b, ins.map (·.2), none⟩ else if s = 1 then
    pure ⟨b, ins.map (·.2), some ⟨← word, ← word, ← size >>= many word, ← blob⟩⟩ else failure
/-- A block: its transactions and nothing after them (the header is outside). -/
def parse (s : Str) : Option (List Tx) := match (size >>= many readTx) s with | some (l, []) => some l | _ => none

/-- What was mined, with heights: all transactions' bodies; bodies, those with a bundle. -/
structure Chain where (len : Nat) (all : List (Nat × Body))
def Chain.bodies (ch : Chain) : List (Nat × Body) := ch.all.filter (·.2.eff.on)
/-- What the bundles took in, less what they let out. The test pool ≥ 0 is left out here, as it is claimed; nodes keep it. -/
def Chain.pool (ch : Chain) : Int := -(ch.bodies.map fun b => b.2.eff.vb + (b.2.fee : Int)).sum
/-- The rules on one transaction (an action or an output needs an input, or value leaving the pool); gives the txid. -/
def Tx.ok (t : Tx) : Pg W := do
  let b := t.body; let x := b.eff
  need (b.pairs.length = x.rks.length ∧ b.fee ≤ MAX ∧ x.rks.Pairwise (· < ·) ∧ (∀ s ∈ t.stamp, s.guests.Pairwise (· < ·)) ∧
    (if x.on then 0 ∉ b.words else t.stamp = none ∧ b.fee = 0) ∧ t.sigs.length = x.ins.length ∧
    ((x.outs.map (·.2)).sum : Nat) ≤ ((x.ins.map (·.amt)).sum : Nat) + x.vb + b.fee ∧ (x.outs ≠ [] ∨ x.rks ≠ [] → x.ins = [] → 0 < x.vb + b.fee))
  let m ← x.m
  let _ ← (x.ins.zip t.sigs).mapM fun i => do Pg.sig i.1.alg i.1.key (← h .tsig [m, i.1.id]) i.2 (pure ())
  x.txid
variable (c : Cfg) (Hi : Hist) (acc : W → W → Str → Bool)
/-- The rules on a stamp and the bundles it covers; acc (anchor, name of the words, proof) is ANY function. Gives what is owed and what block takes:
the COMPUTED name, so no claim sees the test n = cT; a node that ticks the carried word needs it. -/
def stamp (s : Hi.St) (ht : Nat) (cov : List Body) (t : StampPart) : Pg ((W × W) × W × List W) := do
  let e ← get ((Hi.seen s).find? (·.2 = t.anchor))
  let ws := sorted (cov.flatMap (·.words))
  let n ← name c .tg ws
  let A ← name c .wd (sorted (← cov.mapM (·.word c e.1)))
  need (c.names ht e.1 ∧ ws.length < c.room ∧ (cov.flatMap (·.eff.rks)).Nodup ∧ (cov.map fun b => (b.eff.fcw, b.fee)).Nodup ∧
    n = t.cT ∧ acc t.anchor A t.proof)
  pure ((t.anchor, A), n, ws)
/-- arch: what tick took, block by block (no rule reads it; hosts do). -/
structure View where (st : Hi.St) (ch : Chain) (owed : List (W × W)) (arch : List (List (W × List W)))
/-- One block: the stamps' lists, put together, are the stripped txids in some order (254 stamps at the real dials); single use of input ids; expiry;
the other block rules. -/
def block (v : View Hi) (s : Str) : Pg (View Hi) := do
  let txs ← get (parse s)
  let ids ← txs.mapM (·.ok)
  let ht := v.ch.len; let all := v.ch.all ++ txs.map fun t => (ht, t.body)
  let bare := (ids.zip txs).filter fun x => x.2.body.eff.on ∧ x.2.stamp.isNone
  let full := txs.filterMap fun t => t.stamp.map (t.body, ·)
  let new := (txs.filter (·.body.eff.on)).flatMap (·.body.words)
  need (s.length ≤ c.cap ∧ ht < 2 ^ 32 ∧ ids.Nodup ∧ (full.flatMap (·.2.guests)).Perm (bare.map (·.1)) ∧ new.Nodup ∧
    (∀ b ∈ v.ch.bodies, c.ep ht ≤ c.ep b.1 + 1 → ∀ w ∈ b.2.words, w ∉ new) ∧ (all.flatMap fun b => b.2.eff.ins.map (·.id)).Nodup ∧
    c.ep ht ≤ c.emax ∧ (full.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj ∧ ∀ t ∈ txs, t.body.eff.exp = 0 ∨ ht ≤ t.body.eff.exp)
  let r ← full.mapM fun x => stamp c Hi acc v.st ht (x.1 :: (bare.filter (·.1 ∈ x.2.guests)).map (·.2.body)) x.2
  pure ⟨← Hi.tick v.st ht (r.map (·.2)), ⟨ht + 1, all⟩, v.owed ++ r.map (·.1), v.arch ++ [r.map (·.2)]⟩
/-- The validator, from genesis. -/
def validate (bs : List Str) : Pg (View Hi) := do bs.foldlM (block c Hi acc) ⟨← Hi.init, ⟨0, []⟩, [], []⟩
/-- The same with no list of old input ids: ids are tested inside a block only. ALONE it takes replays and respends; it needs the coin set. -/
def onto (v : View Hi) : Str → Pg (View Hi) :=
  block c Hi acc { v with ch := ⟨v.ch.len, v.ch.all.map fun b => (b.1, { b.2 with eff := { b.2.eff with ins := [] } })⟩ }
def forget (bs : List Str) : Pg (View Hi) := do bs.foldlM (onto c Hi acc) ⟨← Hi.init, ⟨0, []⟩, [], []⟩
end PrimeDesign
