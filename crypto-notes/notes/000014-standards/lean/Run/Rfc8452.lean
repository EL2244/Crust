import Run.Rfc5116
import Standards.Rfc8452

/-! An element of the field is given as a string, or as the number whose bit `i` is the coefficient of `x^i`. Where the
text has a function in words and in pseudocode, an operation runs both. -/
namespace Run.Rfc8452
open Standards Standards.Rfc8452 Standards.Rfc8452.Pseudocode

def withKey (K : Bytes) (f : {n : Nat} → [KeyLength n] → Vector Byte n → Option (List Value)) : Option (List Value) :=
  (vector? 16 K >>= f) <|> (vector? 32 K >>= f)

def strings (X : List Value) : Option (List Fips197.Block) := X.mapM fun | .bytes s => vector? 16 s | _ => none

/-- One value if the two agree. -/
def both (x y : Option Bytes) : List Value := if x = y then Rfc5116.result x else Rfc5116.result x ++ Rfc5116.result y

instance (l m n) : Decidable (RecommendedMessages l m n) := by unfold RecommendedMessages; infer_instance

def ops : List Op := Basic.ops ++ Rfc5116.aead registry ++ [
  ("gcm-siv-messages", fun
    | [.int (.ofNat m), .int (.ofNat n)] =>
      some [.bits ([limits256, limitsRandom, limits1024].map (RecommendedMessages · m n))]
    | _ => none),
  -- The lines of the limits, one after another.
  ("gcm-siv-limits", fun
    | [.int (.ofNat u), .int (.ofNat a)] =>
      some (match limitsRepeated u a with
        | some limits => limits.flatMap fun line => [.int line.1, .int line.2]
        | none => [.fail])
    | _ => none),
  ("polyval-constants", fun | [] => some [.int irreducible.toNat, .int x_128.toNat, .bytes (string x_128)] | _ => none),
  ("polyval-x", fun | [.int (.ofNat i)] => if h : _ then some [.int (x (n := 128) i h).toNat] else some [.fail] | _ => none),
  ("polyval-element", fun | [.bytes s] => do some [.int (element (← vector? 16 s)).toNat] | _ => none),
  -- The sum, the product and dot.
  ("polyval-field", fun
    | [.bytes a, .bytes b] => do
      let (a, b) := (element (← vector? 16 a), element (← vector? 16 b))
      some [.bytes (string (a ^^^ b)), .bytes (string (a • b)), .bytes (string (dot a b))]
    | _ => none),
  ("POLYVAL", fun
    | [.bytes key, .bytes input] => do
      if h : _ then some [.bytes (POLYVAL_bytes (← vector? 16 key) input h)] else some [.fail]
    | _ => none),
  ("POLYVAL-strings", fun | .bytes H :: X => do some [.bytes (POLYVAL_strings (← vector? 16 H) (← strings X))] | _ => none),
  ("GHASH-strings", fun
    | .bytes H :: X => do
      let X ← strings X
      if h : _ then some [.bytes (GHASH_strings (← vector? 16 H) X h)] else some [.fail]
    | _ => none),
  -- mulX_GHASH, mulX_POLYVAL and ByteReverse.
  ("mulX", fun
    | [.bytes s] => do
      let s ← vector? 16 s
      some [.bytes (mulX_GHASH s), .bytes (mulX_POLYVAL s), .bytes (ByteReverse s)]
    | _ => none),
  ("gcm-siv-AES", fun
    | [.bytes K, .bytes b] => withKey K fun K => do some [.bytes (AES K (← vector? 16 b))]
    | _ => none),
  ("little-endian", fun
    | [.int (.ofNat i)] =>
      if h : i < 2 ^ 32 then
        let s := little_endian_uint32 ⟨i, h⟩
        some [.bytes s, .int (read_little_endian_uint32 s), .bytes (little_endian_uint64 i)]
      else if h : _ then some [.bytes (little_endian_uint64 i h)] else some [.fail]
    | _ => none),
  ("derive-keys", fun
    | [.bytes K, .bytes N] => withKey K fun K => do
      let N ← vector? 12 N
      some (both (some (messageKeys K N).1) (some (derive_keys K N).1) ++ both (some (messageKeys K N).2) (some (derive_keys K N).2))
    | _ => none),
  ("right-pad", fun | [.bytes s] => some (both (padded s) (right_pad_to_multiple_of_16_bytes s)) | _ => none),
  ("length-block", fun
    | [.int (.ofNat a), .int (.ofNat p)] => if h : _ then some [.bytes (lengthBlock a p h)] else some [.fail]
    | _ => none),
  ("gcm-siv-series", fun | [.bytes A, .bytes P] => if h : _ then some [.bytes (series A P h)] else none | _ => none),
  -- The tag and the initial counter block.
  ("gcm-siv-tag", fun
    | [.bytes K, .bytes N, .bytes S] => withKey K fun K => do
      let T := tag K (← vector? 12 N) (← vector? 16 S)
      some [.bytes T, .bytes (initialCounter T)]
    | _ => none),
  ("gcm-siv-CTR", fun
    | [.bytes K, .bytes b, .bytes s] => withKey K fun K => do
      let b ← vector? 16 b
      some (both (some (counterMode K b s)) (some (AES_CTR K b s)))
    | _ => none),
  ("gcm-siv-encrypt", fun
    | [.bytes K, .bytes N, .bytes P, .bytes A] => withKey K fun K => do
      let N ← vector? 12 N
      some (both (if h : _ then some (encrypt K N P A h) else none) ((·.toList) <$> Pseudocode.encrypt K N P A))
    | _ => none),
  ("gcm-siv-decrypt", fun
    | [.bytes K, .bytes N, .bytes C, .bytes A] => withKey K fun K => do
      let N ← vector? 12 N
      some (both (if h : _ then Vector.toList <$> decrypt K N C A h else none) ((·.toList) <$> Pseudocode.decrypt K N C A))
    | _ => none)]

end Run.Rfc8452
