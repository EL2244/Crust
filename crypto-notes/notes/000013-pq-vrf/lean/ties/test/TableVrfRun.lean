import Replay
import VrfRefine.TableVrfHash.Statement
import VrfRefine.TableVrfHash.Proof.Sha256
import VrfRefine.TableVrf.Statement.Lottery
/-! TableVrfRun WHO FILE KEY STRIDE [CONTROL]: plays key number KEY of a file in designs/d-hash/rust/tests/data, and each STRIDE-th
of its rows, as src/vectors.rs does. WHO is verifier or owner, which run the translated crate on its translated hash module, or
model, which runs the definitions of Vrf.Hash on Sha256.plain, which equals Sha256.sha256. On a tree, model verifies and evaluates, and model-owner makes
the key and proves. A control names a field of which one bit changes in each row
(seed, key, account, slot, message, output, proof, beacon, gap), or it is short (a proof lacks its last byte), missing (the
first beacon of the window is not handed over) or half (the rate is half of the cap). -/
open Aeneas Aeneas.Std Replay table_vrf VrfRefine Vrf.Hash
open TableVrf (onTable onChains onDraws)
open chain_tree (Layout)

instance : table_vrf.Ext := TableVrfHash.crate
def u32 (n : Nat) : U32 := ⟨BitVec.ofNat 32 n⟩
def altered (what : String) : Play Bool := return (← get).flip = what
/-- Changes a bit of the byte at place i, taken round the string. An empty string gains a byte. -/
def turned (b : ByteArray) (i : Nat) : ByteArray := if b.size = 0 then b.push 0 else b.set! (i % b.size) (b[i % b.size]! ^^^ 1 <<< (i % 8).toUInt8)
def field (what s : String) (row := 0) : Play ByteArray := do
  let b := unhex (s.drop 1).toString
  if what = "proof" ∧ (← altered "short") then return b.extract 0 (b.size - 1)
  return if ← altered what then turned b (37 * row) else b
def number (what s : String) : Play Nat := return if ← altered what then s.toNat! ^^^ 1 else s.toNat!
def tally (label : String) (agrees : Bool) : Play Unit :=
  modify fun c => if agrees then { c with agree := c.agree + 1 } else { c with differ := label :: c.differ }
/-- Compares a result with the file's value. none is a refusal. -/
def same (label : String) (want : ByteArray) : Option ByteArray → Play Unit
  | some got => tally label (got.data = want.data)
  | none => tally "refused" false
def seedOf (b : ByteArray) : Play types.Seed := call (types.Seed.from_bytes (array _ b))
def slotOf (c : Nat) : Play types.Slot := must "slot" (types.Slot.new (u32 c))
def output (y : types.Output) : Play ByteArray := ofArray <$> call y.to_bytes

/-! ## Values of the model -/
def list (b : ByteArray) : Common.Bytes := b.toList.map fun x => .ofNat _ x.toNat
def str (n : Nat) (b : ByteArray) : Str n := Rust.fix n (list b)
def back (l : Common.Bytes) : ByteArray := ⟨(l.map (·.val.toUInt8)).toArray⟩
def sha (m : Common.Bytes) : Node := Rust.fix 32 (Sha256.plain m)
/-- The proof p with wire p = b, if b is n bytes and then whole nodes. -/
def unwire (n : Nat) (b : ByteArray) : Option (Str n × List Node) :=
  let p := (str n b, (List.range ((b.size - n) / 32)).map fun i => str 32 (b.extract (n + 32 * i) (n + 32 * i + 32)))
  if wire p = list b then some p else none
def shown {n} (y : Str n) : ByteArray := back (.ofFn y)
/-- The model runs in the monad Option, where no call fails. In Id, or inlined, the compiler would hash again for each byte that is read. -/
@[noinline] def kept {P} (H : (Common.Bytes → Node) → P → Node) (p : P) : Option Node := some (H sha p)

/-! ## Trees -/
structure Open where (slot : Nat) (message output proof : ByteArray)
def opens (rows : List (List String × Nat)) : Play (List Open) := rows.mapM fun
  | ([c, m, y, π], i) => return ⟨← number "slot" c, ← field "message" m i, ← field "output" y i, ← field "proof" π i⟩
  | _ => throw "not an opening"
def merkle (who : String) (seed pk : ByteArray) (rows : List Open) : Play Unit := do
  match who with
  | "verifier" => for r in rows do
      same "output" r.output ((← call (TableVrf.Table.check (slice pk) (u32 r.slot) (slice r.message) (slice r.proof))).map ofArray)
  | "owner" =>
    let k ← call (table.SecretKey.generate (← seedOf seed))
    same "key" pk (ofArray (← call (table.SecretKey.impl.public_key k >>= (·.to_bytes))))
    for r in rows do
      same "output" r.output (← output (← call (k.evaluate (← slotOf r.slot) (slice r.message))))
      same "proof" r.proof (ofArray (← call (k.prove (← slotOf r.slot) >>= (·.to_bytes))))
  | "model-owner" =>
    same "key" pk (shown <$> Table.key (kept onTable) 20 (str 32 seed))
    for r in rows do same "proof" r.proof ((back ∘ wire) <$> Table.prove (kept onTable) 20 (str 32 seed) (str 48 pk) (Fin.ofNat _ r.slot))
  | _ => for r in rows do
      let c := Fin.ofNat (2 ^ 20) r.slot
      same "output" r.output (shown <$> (unwire 16 r.proof >>= Table.verify (kept onTable) 20 (str 48 pk) c (list r.message)).join)
      same "eval" r.output (shown <$> Table.eval (kept onTable) 20 (str 32 seed) (str 48 pk) c (list r.message))
def chained (l : Layout) (who : String) (seed pk : ByteArray) (rows : List Open) : Play Unit := do
  let s := TableVrf.Chain.shape
  match who with
  | "verifier" => for r in rows do
      same "output" r.output ((← call (TableVrf.Chain.check l (slice pk) (u32 r.slot) (slice r.message) (slice r.proof))).map ofArray)
  | "owner" =>
    let mut k ← call (chain_tree.SecretKey.generate (← seedOf seed) l)
    same "key" pk (ofArray (← call (k.public_key >>= (·.to_bytes))))
    for r in rows do
      let (y, k₁) ← call (k.evaluate (← slotOf r.slot) (slice r.message))
      let (π, k₂) ← call (k₁.prove (← slotOf r.slot))
      k := k₂
      same "output" r.output (← output y)
      same "proof" r.proof (ofArray (← call π.to_bytes))
  | "model-owner" =>
    same "key" pk (shown <$> ChainTree.key (kept onChains) s (str 32 seed))
    for r in rows do
      same "proof" r.proof ((back ∘ wire) <$> ChainTree.prove (kept onChains) s (str 32 seed) (TableVrf.Chain.place l (Fin.ofNat _ r.slot)))
  | _ => for r in rows do
      let p := TableVrf.Chain.place l (Fin.ofNat _ r.slot)
      same "output" r.output (shown <$> (unwire 32 r.proof >>= ChainTree.verify (kept onChains) s (str 32 pk) p (list r.message)).join)
      same "eval" r.output (shown <$> ChainTree.eval (kept onChains) s (str 32 seed) (str 32 pk) p (list r.message))

/-! ## Lotteries -/
open lottery in
def termsOf (window m epoch chains : Nat) : Play terms.Terms := do
  must "terms" (terms.Terms.new ⟨u32 window, u32 epoch, u32 m, u32 chains⟩ (← must "cap" (terms.Rate.new 1#u32 1000#u32)))
/-- The beacons of the vectors hash the epoch and the account that the file names. -/
def beacon (account : ByteArray) (e : Nat) : Play (Std.Array U8 32#usize) := call do
  let h ← table_vrf_hash.sha256.Sha256.new TableVrfHash.single
  let h ← h.absorb TableVrfHash.single (sliceOf [u32 e])
  h.finish_with TableVrfHash.single (slice account) >>= node.NodeU32.to_bytes
def beacons (account : ByteArray) (first stop : Nat) : Play lottery.draw.Beacons := do
  let mut all := Array.mkEmpty (stop - first)
  for e in [first:stop] do all := all.push (← beacon account e)
  if ← altered "beacon" then all := all.modify (all.size - 1) fun b => array _ (turned (ofArray b) stop)
  call (lottery.draw.Beacons.starting_at (u32 first) (sliceOf all.toList))
open lottery in
def drawn (who : String) (head : List String) (rows : List (List String × Nat)) : Play Unit := do
  let [window, m, epoch, chains, count] := (head.take 5).map (·.toNat!) | throw "not a lottery"
  let [seed, pk, named] := head.drop 5 | throw "not a lottery"
  let (seed, pk, account, named) := (← field "seed" seed, ← field "key" pk, ← field "account" named, ← field "" named)
  let rows ← opens (rows.map fun (r, i) => (r.insertIdx 1 "x", i))
  let t ← termsOf window m epoch chains
  let half ← altered "half"
  let rate ← must "rate" (terms.Rate.new 1#u32 (if half then 2000#u32 else 1000#u32))
  match who with
  | "verifier" => for r in rows do
      let first := r.slot / window * window / epoch + (← altered "missing").toNat
      let B ← beacons named first (r.slot / epoch + 1)
      same "output" r.output ((← call (TableVrf.Lottery.check t (array _ account) B rate (slice pk) (u32 r.slot) (slice r.proof))).map ofArray)
  | "owner" =>
    let mut k ← call (owner.SecretKey.generate (← seedOf seed) t (array _ account))
    same "key" pk (ofArray (← call (owner.SecretKey.impl.public_key k >>= (·.to_bytes))))
    let B ← beacons named 0 (2 ^ 20 / epoch)
    let mut found := #[]
    for _ in [:2 ^ 20] do
      let (r, k') ← call (k.next_candidate B)
      k := k'
      let some c ← unwrap "next" r | break
      found := found.push c
    tally "count" (found.size = count)
    for r in rows do
      let won ← (found.find? (·.slot.val = r.slot)).bindM fun c => must "claim" (c.claim rate)
      same "output" r.output (← won.mapM (output ·.1))
      same "proof" r.proof (← won.mapM fun w => ofVec <$> call w.2.to_bytes)
  | _ =>
    let h := chains.log2
    if ok : (window ∣ 2 ^ 20 ∧ epoch ∣ window ∧ 2 ^ h ∣ 2 ^ 20 / window) ∧ 0 < m ∧ m ≤ window then
      let T := Lottery.row window epoch m h ok.1 ok.2
      let ρ : Lottery.Rate := if half then ⟨1, 2000, by decide⟩ else Lottery.thousandth
      let turn ← altered "beacon"
      same "key" pk (shown <$> ChainTree.key (kept onDraws) T.shape (str 32 seed))
      for r in rows do
        let first := r.slot / window * window / epoch
        let table := (Array.range (r.slot / epoch + 1 - first)).map fun i =>
          let b := shown (sha (be 4 (first + i) ++ list named))
          list (if turn ∧ first + i = r.slot / epoch then turned b i else b)
        let β (e : Nat) : Node := Rust.fix 32 (table.getD (e - first) [])
        let c : Fin T.slots := Fin.ofNat (2 ^ 20) r.slot
        same "output" r.output (shown <$> (unwire 32 r.proof >>= T.verify (kept onDraws) (str 32 pk) (str 32 account) β c ρ).join)
        -- The model's owner walks a chain for each draw, so it claims only early wins in long epochs.
        if epoch > 1 ∧ r.slot < 2 ^ 14 then
          let won := T.claim (kept onDraws) (str 32 seed) (str 32 pk) (str 32 account) β c ρ
          same "claim" (r.output ++ r.proof) (won.join.map fun w => shown w.1 ++ back (wire w.2))
    else throw "terms refused"

/-- The gaps at one beacon, by both searches. -/
def gaps (who : String) (rows : List (List String × Nat)) : Play Unit := do
  let G ← call (lottery.terms.Terms.ONE_BEACON >>= lottery.gap.Gaps.new)
  for (r, _) in rows do
    let [n, y] := r | throw "not a gap"
    let (n, y) := (← number "gap" n, ← field "" y)
    if who = "model" then
      tally "gap" (Lottery.oneBeacon.gap (str 32 y) = n)
      tally "quick" (Lottery.oneBeacon.gapQuick (str 32 y) = n)
    else
      let u ← call (node.NodeU32.from_bytes (array _ y) >>= lottery.fraction.Fraction.from_node)
      tally "gap" ((← call (if who = "owner" then G.gap u else G.gap_vartime u)).val = n)

def main : List String → IO UInt32
  | who :: file :: key :: stride :: flip => do
    let lines := (← IO.FS.lines file).toList.map (·.splitOn " ")
    let head (l : List String) := l.head? = some "tree" ∨ l.head? = some "lottery"
    let mine := ((lines.splitBy fun _ l => !head l).getD key.toNat! [])
    let some top := mine.head? | return 2
    let rows := ((mine.filter (!head ·)).map (·.tail)).zipIdx.filter (·.2 % stride.toNat! = 0)
    let part : Play Unit := match top with
      | ["tree", "1", "0", s, k] => do merkle who (← field "seed" s) (← field "key" k) (← opens rows)
      | ["tree", "1024", l, s, k] => do
        chained (if l = "0" then .Consecutive else .Interleaved) who (← field "seed" s) (← field "key" k) (← opens rows)
      | "lottery" :: h => drawn who h rows
      | _ => gaps who rows
    let start ← IO.monoMsNow
    match ← (part.run { lines := [], flip := flip.headD "none" }).run with
    | .error e => IO.println s!"stopped: {e}"; return 1
    | .ok (_, c) =>
      let refused := c.differ.count "refused"
      IO.println s!"agree {c.agree} refused {refused} differ {c.differ.length - refused} ms {(← IO.monoMsNow) - start}"
      return if c.differ = [] ∧ c.agree > 0 then 0 else 1
  | _ => pure 2
