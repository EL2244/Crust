import Run.Rfc5116
import Standards.Rfc8439

/-! A state is given as it is printed: 16 words, each with its most significant byte first. Where the text has a
function in words and in pseudocode, an operation runs both. -/
namespace Run.Rfc8439
open Standards Standards.Rfc8439 Standards.Rfc8439.Pseudocode

def word (n : Nat) : Option Word := if h : _ then some (.ofNatLT n h) else none

def stateOf (x : Bytes) : Option State := do
  let x ← vector? 64 x
  some (.ofFn fun i => .ofNat 32 (natOfBytesBE (block 4 x.toList ⟨i, by simp⟩)))

def printed (s : State) : Value := .bytes (s.map (bytesBE (n := 4))).flatten

def index (i : Nat) : Option (Fin 16) := if h : _ then some ⟨i, h⟩ else none

/-- One value if the two agree. -/
def both (x y : Bytes) : List Value := if x = y then [.bytes x] else [.bytes x, .bytes y]

instance (x) : Decidable (PermittedNonces x) := by unfold PermittedNonces; infer_instance
instance (x) : Decidable (Partitioned x) := by unfold Partitioned; infer_instance
instance (x) : Decidable (RecommendedKeys x) := by unfold RecommendedKeys; infer_instance
instance (x) : Decidable (RecommendedConstants x) := by unfold RecommendedConstants; infer_instance
instance (x y) : Decidable (PermittedTruncation x y) := by unfold PermittedTruncation; infer_instance

/-- A sender, given as its first 4 bytes followed by its values of 8 bytes. -/
def sender : Value → Option (Vector Byte 4 × List (Vector Byte 8))
  | .bytes x => do some (← vector? 4 (x.take 4), (List.finRange _).map (block 8 (x.drop 4)))
  | _ => none

def vectors (n : Nat) (x : List Value) : Option (List (Vector Byte n)) := x.mapM fun | .bytes x => vector? n x | _ => none

def ops : List Op := Basic.ops ++ Rfc5116.aead registry ++ [
  ("chacha-nonces", fun x => do some [.bits [PermittedNonces (← vectors 12 x)]]),
  ("chacha-senders", fun x => do some [.bits [Partitioned (← x.mapM sender)]]),
  ("poly1305-keys", fun x => do some [.bits [RecommendedKeys (← vectors 32 x)]]),
  ("chacha-constants", fun x => do some [.bits [RecommendedConstants (← vectors 4 x)]]),
  ("chacha-quarter", fun
    | [.int (.ofNat a), .int (.ofNat b), .int (.ofNat c), .int (.ofNat d)] => do
      let (a, b, c, d) := quarterRound (← word a) (← word b) (← word c) (← word d)
      some ([a, b, c, d].map (.int ·.toNat))
    | _ => none),
  ("chacha-QUARTERROUND", fun
    | [.bytes s, .int (.ofNat x), .int (.ofNat y), .int (.ofNat z), .int (.ofNat w)] => do
      let (x, y, z, w) := (← index x, ← index y, ← index z, ← index w)
      if h : _ then some [printed (QUARTERROUND (← stateOf s) x y z w h)] else none
    | _ => none),
  ("chacha-setup", fun
    | [.bytes k, .int (.ofNat c), .bytes n] => do some [printed (setup (← vector? _ k) (← word c) (← vector? _ n))]
    | _ => none),
  ("chacha-inner", fun
    | [.bytes s, .int (.ofNat n)] => do
      let s ← stateOf s
      let (x, y) := (Nat.repeat (diagonalRound ∘ columnRound) n s, Nat.repeat inner_block n s)
      some (if x = y then [printed x] else [printed x, printed y])
    | _ => none),
  ("chacha-serialize", fun | [.bytes s] => do some [.bytes (serialize (← stateOf s))] | _ => none),
  ("chacha-block", fun
    | [.bytes k, .int (.ofNat c), .bytes n] => do
      let (k, c, n) := (← vector? _ k, ← word c, ← vector? _ n)
      some (both (blockFunction k c n) (chacha20_block k c n))
    | _ => none),
  -- The state at the end of the block function.
  ("chacha-final", fun
    | [.bytes k, .int (.ofNat c), .bytes n] => do
      some [printed (words (n := 16) (blockFunction (← vector? _ k) (← word c) (← vector? _ n)))]
    | _ => none),
  ("chacha-fits", fun
    | [.int (.ofNat c), .int (.ofNat length)] => do some [.bits [Fits (← word c) length]]
    | _ => none),
  ("chacha-keystream", fun
    | [.bytes k, .int (.ofNat c), .bytes n, .int (.ofNat blocks)] => do
      let c ← word c
      if h : _ then some [.bytes (keystream (← vector? _ k) c (← vector? _ n) blocks h)] else some [.fail]
    | _ => none),
  ("chacha20", fun
    | [.bytes k, .int (.ofNat c), .bytes n, .bytes p] => do
      let (k, c, n) := (← vector? _ k, ← word c, ← vector? _ n)
      if h : Fits c p.length then some (both (ChaCha20 k c n p h) (chacha20_encrypt k c n p h)) else some [.fail]
    | _ => none),
  ("chacha-slice", fun
    | [.bytes x, .int (.ofNat i), .int (.ofNat j)] => if h : _ then some [.bytes (slice x i j h)] else some [.fail]
    | _ => none),
  ("poly1305-aes-key", fun
    | [.bytes r, .bytes k, .bytes n] => do
      let k ← vector? _ k
      some [.bytes (originalKey (← vector? _ r) (Fips197.AES_128 · k) (← vector? _ n))]
    | _ => none),
  -- The clamped r as a number, from the words and from the pseudocode.
  ("poly1305-clamp", fun
    | [.bytes r] => do
      some [.int (natOfBytesLE (clamped (← vector? _ r))), .int (clamp (natOfBytesLE r))]
    | _ => none),
  ("poly1305-P", fun | [] => some [.int P] | _ => none),
  ("poly1305-blocks", fun | [.bytes m] => some ((blocks m).map .bytes) | _ => none),
  ("poly1305", fun
    | [.bytes k, .bytes m] => do let k ← vector? _ k; some (both (Poly1305 k m) (poly1305_mac m k))
    | _ => none),
  ("poly1305-nonce", fun
    | [.bytes c, .bytes n] => do some [.bytes (extendNonce (← vector? _ c) (← vector? _ n))]
    | _ => none),
  ("poly1305-protocol-nonce", fun
    | [.bytes c, .bytes n] => do if h : _ then some [.bytes (protocolNonce (← vector? _ c) n h)] else some [.fail]
    | _ => none),
  ("poly1305-key-gen", fun
    | [.bytes k, .bytes n] => do
      let (k, n) := (← vector? _ k, ← vector? _ n)
      some (both (oneTimeKey k n) (poly1305_key_gen k n))
    | _ => none),
  ("chacha-padding", fun | [.bytes x] => some (both (padding x.length) (pad16 x)) | _ => none),
  ("chacha-mac-message", fun
    | [.bytes a, .bytes c] => if h : _ then some [.bytes (macMessage a c h)] else none
    | _ => none),
  ("chacha-concatenated", fun inputs => do
    some [.bytes (concatenated (← inputs.mapM fun | .bytes x => some x | _ => none))]),
  ("chacha-original", fun
    | [.bytes k, .int (.ofNat c), .bytes n] => do
      if h : _ then some [.bytes (originalBlock (← vector? _ k) (.ofNatLT c h) (← vector? _ n))] else some [.fail]
    | _ => none),
  ("chacha20-aead-encrypt", fun
    | [.bytes a, .bytes k, .bytes iv, .bytes c, .bytes p] => do
      if h : _ then
        let (C, T) := chacha20_aead_encrypt a (← vector? _ k) iv c p h
        some [.bytes C, .bytes T]
      else some [.fail]
    | _ => none),
  ("chacha-truncation", fun
    | [.int (.ofNat blockSize), .int (.ofNat kept)] => some [.bits [PermittedTruncation blockSize kept]]
    | _ => none)]

end Run.Rfc8439
