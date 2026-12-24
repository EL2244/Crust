import Run.Value
import Standards.Fips180.Fast
import Standards.Fips180.Requirements

/-! A message is given as bytes and its length in bits, a word as a number, and a string of words as bytes. -/
namespace Run.Fips180
open Standards Standards.Fips180

def message (x : Bytes) (n : Nat) : Option Bits :=
  if n ≤ 8 * x.length then some ((bitsOfBytesMsb x).take n) else none

/-- Bits as bytes, the last one filled with zeros. -/
def output (S : Bits) : Value :=
  .bytes (bytesOfBitsMsb (first (8 * ceilDiv S.length 8) (S ++ zeros 7) (by simp [ceilDiv]; omega)))

def words? (w n : Nat) (x : Bytes) : Option (Vector (Word (8 * w)) n) :=
  vector? n ((List.finRange _).map fun i => .ofNat _ (natOfBytesBE (block w x i)))

def ofWords {w : Nat} (H : List (Word (8 * w))) : Value := .bytes (H.flatMap fun x => bytesBE x)

def hash {k d : Nat} (name : String) (f : (M : Bits) → M.length < 2 ^ k → Vector Bool d) (H : Hash) : List Op :=
  let H? (M : Bytes) : Option Bytes := if h : _ then some (H M h) else none
  -- The Monte Carlo test of the validation system: 1000 digests, each of the three before, which one variant
  -- cuts or fills to a given length.
  let monte (x : Bytes) (fit : Bytes → Bytes) : Option (List Value) := do
    let (_, _, c) ← (List.range 1000).foldlM (fun (a, b, c) _ => do some (b, c, ← H? (fit (a ++ b ++ c)))) (x, x, x)
    some [.bytes c]
  [(name, fun
    | [.bytes x, .int (.ofNat n)] => do
      let M ← message x n
      if h : _ then some [output (f M h)] else some [.fail]
    | _ => none),
  (name ++ "-truncated", fun
    | [.int (.ofNat s), .bytes x, .int (.ofNat n)] => do
      let M ← message x n
      if h : _ then some [output (truncatedDigest f s M h)] else some [.fail]
    | _ => none),
  (name ++ "-sizes", fun | [] => some [.int H.B, .int H.L, .int H.max] | _ => none),
  (name ++ "-bytes", fun
    | [.bytes x] => do some [.bytes (← H? x)]
    | [.bytes x, .int (.ofNat times)] => do some [.bytes (← H? (List.replicate times x).flatten)]
    | _ => none),
  (name ++ "-monte", fun
    | [.bytes x] => monte x id
    | [.bytes x, .int (.ofNat n)] => monte x fun M => (M ++ List.replicate n 0).take n
    | _ => none)]

def shift (name : String) (f : {w : Nat} → (n : Nat) → Word w → n < w → Word w) : Op :=
  (name, fun
    | [.int (.ofNat w), .int (.ofNat n), .int (.ofNat x)] =>
      if h : _ then some [.int (f n (.ofNat w x) h).toNat] else some [.fail]
    | _ => none)

def logical (name : String) (f : {w : Nat} → Word w → Word w → Word w → Word w) : Op :=
  (name, fun
    | [.int (.ofNat w), .int (.ofNat x), .int (.ofNat y), .int (.ofNat z)] =>
      some [.int (f (.ofNat w x) (.ofNat w y) (.ofNat w z)).toNat]
    | _ => none)

def sigmas {w : Nat} (name : String) (fs : List (Word w → Word w)) : Op :=
  (name, fun | [.int (.ofNat x)] => some (fs.map fun f => .int (f (.ofNat w x)).toNat) | _ => none)

def onBlock {w n : Nat} (name : String)
    (f : Vector (Word (8 * w)) n → Block (8 * w) → Vector (Word (8 * w)) n) : Op :=
  (name, fun | [.bytes H, .bytes M] => do some [ofWords (f (← words? w n H) (← words? w 16 M)).toList] | _ => none)

def schedule {w : Nat} (name : String) (f : Block (8 * w) → (t : Nat) → Vector (Word (8 * w)) t) : Op :=
  (name, fun | [.bytes M, .int (.ofNat t)] => do some [ofWords (f (← words? w 16 M) t).toList] | _ => none)

def truncated (t : Nat) (f : [Truncation t] → Option Value) : Option (List Value) :=
  if h : _ then have : Truncation t := ⟨h⟩; do some [← f] else some [.fail]

instance (w) : Decidable (PermittedWordSize w) := by unfold PermittedWordSize; infer_instance
instance (t) : Decidable (SHA512_t.PermittedLength t) := by unfold SHA512_t.PermittedLength; infer_instance

def ops : List Op :=
  hash "SHA-1" @SHA1 SHA1.bytes ++ hash "SHA-224" @SHA224 SHA224.bytes ++ hash "SHA-256" @SHA256 SHA256.bytes ++
  hash "SHA-384" @SHA384 SHA384.bytes ++ hash "SHA-512" @SHA512 SHA512.bytes ++
  hash "SHA-512/224" @SHA512_224 SHA512_224.bytes ++ hash "SHA-512/256" @SHA512_256 SHA512_256.bytes ++
  hash "SHA-1-alternate" @Alternate.SHA1 (.ofBitsMsb 64 20 (2 ^ 61) @Alternate.SHA1) ++ [
  ("word", fun | [.bits x] => do some [.int (word (← vector? x.length x)).toNat] | _ => none),
  ("PermittedWordSize", fun | [.int (.ofNat w)] => some [.bits [PermittedWordSize w]] | _ => none),
  shift "SHR" (fun n x h => SHR n x h), shift "ROTR" (fun n x h => ROTR n x h), shift "ROTL" (fun n x h => ROTL n x h),
  logical "Ch" Ch, logical "Parity" Parity, logical "Maj" Maj,
  sigmas "sigma-256" [SHA256.Sigma0, SHA256.Sigma1, SHA256.σ0, SHA256.σ1],
  sigmas "sigma-512" [SHA512.Sigma0, SHA512.Sigma1, SHA512.σ0, SHA512.σ1],
  ("SHA-1-f-K", fun
    | [.int (.ofNat t), .int (.ofNat x), .int (.ofNat y), .int (.ofNat z)] =>
      if h : _ then some [.int (SHA1.f ⟨t, h⟩ (.ofNat _ x) (.ofNat _ y) (.ofNat _ z)).toNat, .int (SHA1.K ⟨t, h⟩).toNat]
      else none
    | _ => none),
  ("pad512", fun | [.bits M] => if h : _ then some [.bits (pad512 M h)] else none | _ => none),
  ("pad1024", fun | [.bits M] => if h : _ then some [.bits (pad1024 M h)] else none | _ => none),
  ("parse512", fun | [.bits P] => some ((parse512 P).toList.map fun M => ofWords (w := 4) M.toList) | _ => none),
  ("parse1024", fun | [.bits P] => some ((parse1024 P).toList.map fun M => ofWords (w := 8) M.toList) | _ => none),
  schedule (w := 4) "SHA-1-schedule" SHA1.schedule, schedule (w := 4) "SHA-256-schedule" SHA256.schedule,
  schedule (w := 8) "SHA-512-schedule" SHA512.schedule,
  onBlock (w := 4) "SHA-1-block" SHA1.processBlock, onBlock (w := 4) "SHA-1-alternate-block" Alternate.processBlock,
  onBlock (w := 4) "SHA-256-block" SHA256.processBlock, onBlock (w := 8) "SHA-512-block" SHA512.processBlock,
  ("SHA-512/t-name", fun | [.int (.ofNat t)] => some [.bytes (SHA512_t.name t)] | _ => none),
  ("SHA-512/t-permitted", fun | [.int (.ofNat t)] => some [.bits [SHA512_t.PermittedLength t]] | _ => none),
  ("SHA-512/t-IV", fun
    | [.int (.ofNat t)] => truncated t (some (ofWords (w := 8) (SHA512_t.H0 t)))
    | _ => none),
  -- The number of different initial hash values for the `t` below a bound.
  ("SHA-512/t-IV-count", fun
    | [.int (.ofNat n)] => some [.int ((List.range n).filterMap fun t =>
      if h : _ then have : Truncation t := ⟨h⟩; some (SHA512_t.H0 t).toList else none).eraseDups.length]
    | _ => none),
  ("SHA-512/t", fun
    | [.int (.ofNat t), .bytes x, .int (.ofNat n)] => truncated t do
      let M ← message x n
      if h : _ then output (SHA512_t t M h) else none
    | _ => none)]

end Run.Fips180
