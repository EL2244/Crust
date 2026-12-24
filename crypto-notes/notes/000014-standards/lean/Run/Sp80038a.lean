import Run.Basic
import Run.Modes
import Standards.Sp80038a
import Standards.Sp80038a.Requirements

/-! The cipher comes first: a key for AES, or a block size and a string of input and output blocks in turn, outside
which the cipher gives zero. A result has the form of the message, and is `fail` outside the domain of a mode. -/
namespace Run.Sp80038a
open Standards Standards.Sp80038a Run.Modes

structure Cipher where
  b : Nat
  [pos : NeZero b]
  forward : Block b → Block b
  inverse : Block b → Block b

instance (c : Cipher) : NeZero c.b := c.pos

def cipher : List Value → Option (Cipher × List Value)
  | .bytes key :: rest => do some ({ b := 128, forward := ← aes key, inverse := ← aesInverse key }, rest)
  | .int (.ofNat (b + 1)) :: book :: rest => do
    let book ← bits book
    let pairs := (List.finRange _).map fun i =>
      let pair := block (b + 1 + (b + 1)) book i
      (MSB (b + 1) pair, LSB (b + 1) pair)
    let look (pairs : List _) (X : Block (b + 1)) := (pairs.lookup X).getD (zeros _)
    some ({ b := b + 1, forward := look pairs, inverse := look (pairs.map Prod.swap) }, rest)
  | _ => none

def blockOf (b : Nat) (x : Value) : Option (Block b) := do vector? b (← bits x)

/-- A mode on strings under one IV: the size of its segments, its function, and the IV that continues a message
after the segment `X` gave `Y`. -/
structure Mode (b : Nat) where
  s : Nat
  run : Block b → Bits → Option Bits
  next : Block b → (X Y : Bits) → Option (Block b)

/-- A function on `n ≥ 1` segments of `s` bits as a function on strings. -/
def whole (s : Nat) [NeZero s] (f : {n : Nat} → Vector (Vector Bool s) n → 1 ≤ n → Vector (Vector Bool s) n)
    (X : Bits) : Option Bits :=
  if h : len(X) = len(X) / s * s ∧ 1 ≤ len(X) / s then some (f (segments _ s X h.1) h.2).flatten else none

def part (b : Nat) [NeZero b] (f : {n u : Nat} → Blocks b n u → Blocks b n u) (X : Bits) : Option Bits :=
  if h : _ then some (f (.ofBits b X h)).toBits else none

/-- The Monte Carlo test of the validation system: 1000 segments, each taken from the IV or the output so far. -/
def monte {b : Nat} (mode : Mode b) (IV : Block b) (queue X : Bits) : Option Bits := do
  let (_, _, _, Y) ← (List.range 1000).foldlM (init := (IV, queue, X, [])) fun (IV, queue, X, _) _ => do
    let Y ← mode.run IV X
    some (← mode.next IV X Y, (queue ++ Y).drop mode.s, (queue ++ Y).take mode.s, Y)
  some Y

def result (x : Value) : Option Bits → Option (List Value)
  | some Y => do some [← like x Y]
  | none => some [.fail]

/-- The mode takes its own arguments, which are followed by the IV and the message. -/
def withIV (name : String) (mode : (c : Cipher) → List Nat → Option (Mode c.b)) : List Op :=
  let op (f : {b : Nat} → Mode b → Block b → Bits → Option Bits) (args : List Value) := do
    let (c, rest) ← cipher args
    let x :: IV :: own := rest.reverse | none
    let mode ← mode c (← own.mapM fun | .int (.ofNat k) => some k | _ => none)
    result x (f mode (← blockOf c.b IV) (← bits x))
  [(name, op (·.run)), (name ++ "-monte", op fun mode IV => monte mode IV IV)]

def ecb (name : String) (f : (c : Cipher) → {n : Nat} → Vector (Block c.b) n → 1 ≤ n → Vector (Block c.b) n) :
    List Op :=
  let op (g : {b : Nat} → Mode b → Bits → Option Bits) (args : List Value) := do
    let (c, [x]) ← cipher args | none
    result x (g (b := c.b) ⟨c.b, fun _ => whole c.b (f c), fun IV _ _ => some IV⟩ (← bits x))
  [(name, op (·.run (zeros _))), (name ++ "-monte", op fun mode => monte mode (zeros _) [])]

def cfb (name : String) (last : (X Y : Bits) → Bits) (f : {b n s : Nat} → (Block b → Block b) → Block b →
    Vector (Vector Bool s) n → 1 ≤ n ∧ 1 ≤ s ∧ s ≤ b → Vector (Vector Bool s) n) : List Op :=
  withIV name fun
    | c, [s] => some ⟨s,
      fun IV X => if h : _ then have : NeZero s := ⟨by omega⟩; whole s (fun P hn => f c.forward IV P ⟨hn, h⟩) X else none,
      fun IV X Y => some (LSB c.b (IV ++ last X Y))⟩
    | _, _ => none

def ofb (name : String) (f : {b n u : Nat} → (Block b → Block b) → Block b → Blocks b n u → Blocks b n u) : List Op :=
  withIV name fun c _ => some ⟨c.b, fun IV => part c.b (f c.forward IV),
    fun _ X Y => do some ((← vector? c.b X) ^^^ (← vector? c.b Y))⟩

/-- The counter blocks follow the given one by the standard incrementing function on `m` bits. -/
def ctr (name : String) (f : {b n u : Nat} → (Block b → Block b) → Vector (Block b) n → Blocks b n u → Blocks b n u) :
    List Op :=
  withIV name fun
    | c, [m] => some ⟨c.b, fun T₁ X =>
      if h : _ then part c.b (fun P => f c.forward (counters (incrementLSB m · h) T₁ _ P.sizes.1) P) X else none,
      fun _ _ _ => none⟩
    | _, _ => none

instance (m total) : Decidable (PermittedBlocks m total) := by unfold PermittedBlocks; infer_instance
instance {m} (x : List (Vector Bool m)) : Decidable (PermittedNonces x) := by unfold PermittedNonces; infer_instance
instance {b} (x : List (List (Block b))) : Decidable (PermittedCounters x) := by unfold PermittedCounters; infer_instance
instance {m} (inc x n h) : Decidable (PermittedIncrementing (m := m) inc x n h) := by
  unfold PermittedIncrementing; infer_instance
instance {b} (E) (x : List (Block b)) : Decidable (RecommendedIVs E x) := by unfold RecommendedIVs; infer_instance
instance {b} (x : List (Part b)) : Decidable (SameParts x) := by unfold SameParts; infer_instance
instance (s) : Decidable (SegmentSizeTCFB s) := by unfold SegmentSizeTCFB; infer_instance

def each {b n : Nat} (X : Vector (Block b) n) : List Value := X.toList.map fun x => .bits x.toList

def ops : List Op := Basic.ops ++ Modes.ops ++
  ecb "ECB-Encryption" (fun c _ => @ECB_Encryption _ _ c.forward) ++
  ecb "ECB-Decryption" (fun c _ => @ECB_Decryption _ _ c.inverse) ++
  withIV "CBC-Encryption" (fun c _ =>
    some ⟨c.b, fun IV => whole c.b (CBC_Encryption c.forward IV · ·), fun _ _ Y => vector? c.b Y⟩) ++
  withIV "CBC-Decryption" (fun c _ =>
    some ⟨c.b, fun IV => whole c.b (CBC_Decryption c.inverse IV · ·), fun _ X _ => vector? c.b X⟩) ++
  cfb "CFB-Encryption" (fun _ Y => Y) @CFB_Encryption ++ cfb "CFB-Decryption" (fun X _ => X) @CFB_Decryption ++
  ofb "OFB-Encryption" OFB_Encryption ++ ofb "OFB-Decryption" OFB_Decryption ++
  ctr "CTR-Encryption" CTR_Encryption ++ ctr "CTR-Decryption" CTR_Decryption ++ [
  ("term", fun
    | [.int (.ofNat j), .bits X] => do if h : _ then some [.bits [term (← vector? len(X) X) j h]] else some [.fail]
    | _ => none),
  ("assign", fun
    | [.int (.ofNat j), .bits X, .bits [x]] => do
      if h : _ then some [.bits (assign (← vector? len(X) X) j x h)] else some [.fail]
    | _ => none),
  -- n, u, the complete blocks and the last.
  ("partition", fun
    | [.int (.ofNat (b + 1)), .bits X] =>
      if h : _ then
        let P := Blocks.ofBits (b + 1) X h
        some ([Value.int (count len(X) (b + 1)), .int (rest len(X) (b + 1))] ++ each P.complete ++ [Value.bits P.last])
      else some [.fail]
    | _ => none),
  ("pad", fun | [.int (.ofNat (s + 1)), .bits X] => some [.bits (pad (s + 1) X)] | _ => none),
  ("unpad", fun | [.bits X] => if h : _ then some [.bits (unpad X h)] else some [.fail] | _ => none),
  ("increment", fun | [.bits X] => do some [.bits (increment (← vector? len(X) X))] | _ => none),
  -- The part is a number of least significant bits or a mask. The last result is the next initial counter block.
  ("counters", fun
    | [.int (.ofNat m), .bits T₁, .int (.ofNat n)] => do
      if h : _ ∧ _ then
        let T := counters (incrementLSB m · h.2) (← vector? len(T₁) T₁) n h.1
        some (each T ++ [Value.bits (nextInitial m T h)])
      else some [.fail]
    | [.bits mask, .bits T₁, .int (.ofNat n)] => do
      let mask ← vector? len(T₁) mask
      if h : _ ∧ _ then
        let part : Part _ := ⟨mask, h.2⟩
        let T := counters part.increment (← vector? len(T₁) T₁) n h.1
        some (.int part.size :: each T ++ [Value.bits (part.nextInitial T h.1)])
      else some [.fail]
    | _ => none),
  ("SameParts", fun
    | .int (.ofNat b) :: x => do
      let parts ← x.mapM fun mask => do
        let mask ← blockOf b mask
        if h : _ then some (Part.mk mask h) else none
      some [.bits [SameParts parts]]
    | _ => none),
  ("PermittedBlocks", fun
    | [.int (.ofNat m), .int (.ofNat total)] => some [.bits [PermittedBlocks m total]]
    | _ => none),
  ("PermittedNonces", fun
    | .int (.ofNat m) :: x => do some [.bits [PermittedNonces (← x.mapM (blockOf m))]]
    | _ => none),
  -- The counter blocks of a message are one string.
  ("PermittedCounters", fun
    | .int (.ofNat (b + 1)) :: x => do
      let blocks (X : Bits) := (List.finRange _).map (block (b + 1) X)
      some [.bits [PermittedCounters ((← x.mapM bits).map blocks)]]
    | _ => none),
  -- The function is the string of its values at 0, 1, ….
  ("PermittedIncrementing", fun
    | .int (.ofNat m) :: .bits table :: .int (.ofNat n) :: x => do
      let inc (X : Vector Bool m) := (vector? m ((table.drop (m * int X)).take m)).getD X
      let x ← x.mapM (blockOf m)
      if h : _ then some [.bits [PermittedIncrementing inc x n h]] else some [.fail]
    | _ => none),
  ("nonceCounters", fun
    | [.int (.ofNat b), .bits N, .int (.ofNat n)] => do
      let N ← vector? _ N
      if h : _ then some (each (nonceCounters (b := b) N n h)) else some [.fail]
    | _ => none),
  ("nonceIV", fun args => do
    let (c, [x]) ← cipher args | none
    some [← like x (nonceIV c.forward (← blockOf c.b x))]),
  ("RecommendedIVs", fun args => do
    let (c, x) ← cipher args
    some [.bits [RecommendedIVs c.forward (← x.mapM (blockOf c.b))]]),
  -- Each of the three functions is a string of input and output blocks.
  ("TDEA", fun
    | [k₁, k₂, k₃, x] => do
      let DES (book : Value) : Option (Block 64 → Block 64) := do
        let (c, _) ← cipher [.int 64, book]
        if h : c.b = 64 then some fun X => (c.forward (X.cast h.symm)).cast h else none
      some [← like x (TDEA (← DES k₁) (← DES k₂) (← DES k₃) (← blockOf 64 x))]
    | _ => none),
  ("SegmentSizeTCFB", fun | [.int (.ofNat s)] => some [.bits [SegmentSizeTCFB s]] | _ => none)]

end Run.Sp80038a
