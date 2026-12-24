import Run.Value
import Standards.Rfc7693.Fast
import Standards.Rfc7693.Requirements

/-! A string of words is given as the appendices print it, each word with its most significant byte first. -/
namespace Run.Rfc7693
open Standards Standards.Rfc7693

variable [Flavor]

def words? (n : Nat) (x : Bytes) : Option (Vector Word n) :=
  vector? n ((List.finRange _).map fun i => .ofNat _ (natOfBytesBE (block (w / 8) x i)))

def ofWords (v : List Word) : Value := .bytes (v.flatMap fun x => bytesBE (n := w / 8) (x.setWidth _))

def orFail {n : Nat} (x : Option (Vector Byte n)) : List Value := [(x.map fun y => .bytes y).getD .fail]

def fin? (n : Nat) (i : Int) : Option (Fin n) := if h : 0 ≤ i ∧ i.toNat < n then some ⟨i.toNat, h.2⟩ else none

instance {n} (d : Vector _ n) (ll kk) : Decidable (PermittedBlocks d ll kk) := by unfold PermittedBlocks; infer_instance

def flavored (name : String) : List Op := List.map (fun ((op, f) : Op) => (name ++ op, f)) [
  ("-parameters", fun
    | [] => some ([w, r, bb, hashBytes, keyBytes, inputBytes, R1, R2, R3, R4].map fun n : Nat => .int n)
    | _ => none),
  ("-IV", fun | [] => some [ofWords IV.toList] | _ => none),
  ("-word", fun | [.bytes x] => do some [.int (word (← vector? _ x)).toNat] | _ => none),
  ("-words", fun | [.bytes x] => do some [ofWords (words (← vector? _ x)).toList] | _ => none),
  ("-bytes", fun | [.bytes v] => do some [.bytes (bytes (← words? 8 v))] | _ => none),
  ("-p", fun | [.bytes [kk, nn]] => some [ofWords (p kk nn).toList] | _ => none),
  ("-G", fun
    | [.bytes v, .int a, .int b, .int c, .int d, .bytes xy] => do
      let xy ← words? 2 xy
      some [ofWords (G (← words? 16 v) (← fin? 16 a) (← fin? 16 b) (← fin? 16 c) (← fin? 16 d) xy[0] xy[1]).toList]
    | _ => none),
  ("-round", fun
    | [.bytes v, .bytes m, .int (.ofNat i)] => do some [ofWords (round (← words? 16 v) (← words? 16 m) i).toList]
    | _ => none),
  ("-F", fun
    | [.bytes h, .bytes m, .int (.ofNat t), .bits [f]] => do
      some [ofWords (F (← words? 8 h) (← words? 16 m) (.ofNat _ t) f).toList]
    | _ => none),
  ("-dd", fun | [.int (.ofNat kk), .int (.ofNat ll)] => some [.int (dd kk ll)] | _ => none),
  ("-blocks", fun | [.bytes key, .bytes data] => some ((blocks key data).toList.map (.bytes ·.toList)) | _ => none),
  -- The function of 3.3, on blocks that need not fit the lengths.
  ("-padded", fun
    | [.bytes d, .int (.ofNat ll), .int (.ofNat kk), .int (.ofNat nn)] =>
      some (orFail (if h : _ then some (BLAKE2 (.ofFn (block bb d)) ll kk nn h) else none))
    | _ => none),
  ("-PermittedBlocks", fun
    | [.bytes d, .int (.ofNat ll), .int (.ofNat kk)] => some [.bits [PermittedBlocks (.ofFn (block bb d)) ll kk]]
    | _ => none),
  ("", fun
    | [.int (.ofNat nn), .bytes key, .bytes data] => some (orFail (if h : _ then some (digest nn key data h) else none))
    | [.int (.ofNat nn), .bytes key, .bytes data, .int (.ofNat times)] =>
      some (orFail (if h : _ then some (digest nn key (List.replicate times data).flatten h) else none))
    | _ => none),
  -- The digest from the state h and the offset t, with one whole block and a last block to go.
  ("-resume", fun
    | [.int (.ofNat nn), .bytes h, .int (.ofNat t), .bytes d, .bytes last] => do
      let h := F (← words? 8 h) (words (← vector? _ d)) (.ofNat _ (t + bb)) false
      let h := F h (words (← vector? _ (pad last))) (.ofNat _ (t + bb + last.length)) true
      some [.bytes ((bytes h).toList.take nn)]
    | _ => none),
  -- The digest of the digests of six strings, without and with each of four keys, in the sizes of the keys.
  ("-digests", fun args => do
    let args ← args.mapM fun | .bytes x => some x | _ => none
    let digest? (nn : Nat) (key data : Bytes) : Option Bytes := if h : _ then some (digest nn key data h) else none
    let digests ← (args.take 4).mapM fun key => (args.drop 4).mapM fun data => do
      some ((← digest? key.length [] data) ++ (← digest? key.length key data))
    some [.bytes (← digest? 32 [] digests.flatten.flatten)])]

def ints (x : List Nat) : List Value := x.map fun n : Nat => .int n

def identifier : String × List Nat × Hash → Op
  | (name, oid, H) => (name, fun
    | [] => some (ints (oid ++ [H.B, H.L, H.max]))
    | [.bytes M] => if h : _ then some [.bytes (H M h)] else none
    | _ => none)

def identifiers : List Op := List.map identifier [
  ("id-blake2b160", id_blake2b160), ("id-blake2b256", id_blake2b256), ("id-blake2b384", id_blake2b384),
  ("id-blake2b512", id_blake2b512), ("id-blake2s128", id_blake2s128), ("id-blake2s160", id_blake2s160),
  ("id-blake2s224", id_blake2s224), ("id-blake2s256", id_blake2s256)]

instance (oid) : Decidable (RecommendedIdentifier oid) := by unfold RecommendedIdentifier; infer_instance

def ops : List Op :=
  @flavored BLAKE2b "BLAKE2b" ++ @flavored BLAKE2s "BLAKE2s" ++
  identifiers ++ [
  ("BLAKE2b-unkeyed", fun
    | [.int (.ofNat nn), .bytes M] =>
      if hn : _ then if h : _ then some [.bytes ((BLAKE2b.bytes nn hn).hash M h)] else none else some [.fail]
    | _ => none),
  ("BLAKE2s-unkeyed", fun
    | [.int (.ofNat nn), .bytes M] =>
      if hn : _ then if h : _ then some [.bytes ((BLAKE2s.bytes nn hn).hash M h)] else none else some [.fail]
    | _ => none),
  ("macAlgs", fun | [] => some (ints macAlgs) | _ => none),
  ("RecommendedIdentifier", fun args => do
    some [.bits [RecommendedIdentifier (← args.mapM fun | .int (.ofNat n) => some n | _ => none)]]),
  ("rotr", fun
    | [.int (.ofNat w), .int (.ofNat x), .int (.ofNat n)] =>
      if h : _ then some [.int (rotr (.ofNat w x) n h).toNat] else some [.fail]
    | _ => none),
  ("SIGMA", fun | [.int i] => do some (ints (SIGMA[← fin? 10 i].toList.map (·.val))) | _ => none)]

end Run.Rfc7693
