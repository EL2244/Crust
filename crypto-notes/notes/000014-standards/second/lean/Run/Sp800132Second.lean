import Run.Fips198
import Run.Sp80090a
import Standards.Sp800132Second

/-! Strings are given as bits or as bytes. In the operations for 5.4, the KDF appends the complement of its input,
and the means of protection puts the key itself first, as a tag, and adds the parity of the key to each bit. -/
namespace Run.Sp800132Second
open Standards Standards.Fips180 Standards.Fips202 Standards.Sp800132Second

def family {B L : Nat} (name : String) (H : Fips198.HashFunction B L) : List Op :=
  let string : Value → Option Bits
    | .bytes x => some (bitsOfBytesMsb x)
    | .bits x => some x
    | _ => none
  let output (S : Bits) : Value := if 8 ∣ S.length then Fips180.output S else .bits S
  [("pbkdf-" ++ name, fun
    | [P, S, .int (.ofNat C), .int (.ofNat kLen)] => do
      let (P, S) := (← string P, ← string S)
      if h : _ ∧ _ ∧ _ ∧ _ ∧ _ then
        let F : Member B L := ⟨@H, h.1, C⟩
        some ((F.PBKDF ⟨P, S, kLen, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩).elim [.fail, .int 1] fun mk => [output mk])
      else some [.fail]
    | _ => none)]

def segment? (m n start : Nat) : Option (Segment m n) := if h : _ then some ⟨start, h⟩ else none

def kdf {a : Nat} (X : Vector Bool a) : Option (Vector Bool (a + a)) := if a = 0 then none else some (X ++ X.map not)

def path? (m n : Nat) : List Value → Option (Path m n)
  | [.int (.ofNat start)] => .direct <$> segment? m n start
  | [.int (.ofNat start), .int (.ofNat a), .int (.ofNat start')] => do
    return .derived (← segment? m a start) kdf (← segment? _ n start')
  | _ => none

def means (k : Nat) : Protection k :=
  let mask (K : Vector Bool k) (X : Bits) := X.map (· ^^ K.foldl xor false)
  ⟨fun K X => some (K.toList ++ mask K X), fun K X => if K.toList <+: X then some (mask K (X.drop k)) else none⟩

def output {α : Type} (f : α → Bits) (x : Option α) : Option (List Value) := some [x.elim .fail (.bits <| f ·)]

def ops : List Op :=
  family (B := 64) (L := 20) "SHA-1" @SHA1 ++ family (B := 64) (L := 28) "SHA2-224" @SHA224 ++
  family (B := 64) (L := 32) "SHA2-256" @SHA256 ++ family (B := 128) (L := 48) "SHA2-384" @SHA384 ++
  family (B := 128) (L := 64) "SHA2-512" @SHA512 ++
  family (B := 128) (L := 28) "SHA2-512/224" @SHA512_224 ++
  family (B := 128) (L := 32) "SHA2-512/256" @SHA512_256 ++
  family "SHA3-224" (@Sp80090a.sha3 SHA3_224.B 28 SHA3_224) ++
  family "SHA3-256" (@Sp80090a.sha3 SHA3_256.B 32 SHA3_256) ++
  family "SHA3-384" (@Sp80090a.sha3 SHA3_384.B 48 SHA3_384) ++
  family "SHA3-512" (@Sp80090a.sha3 SHA3_512.B 64 SHA3_512) ++
  family "small-9-3" (@Fips198.small 9 3) ++ [
  ("int", fun
    | [.int (.ofNat i)] => some [.bits (Int (.ofNat 32 i))]
    | _ => none),
  ("salt", fun
    | [.bits purpose, .bytes rv] => do
      let v ← vector? rv.length rv
      if h : _ then output id (salt purpose (some v) h) else some [.fail]
    | [.bits purpose, .fail] => output id (salt (n := 16) purpose none)
    | _ => none),
  ("portion", fun
    | [.bits rv, .bits S] =>
      have : Decidable (RandomPortion rv S) := by unfold RandomPortion; infer_instance
      some [.bits [RandomPortion rv S]]
    | _ => none),
  ("disjoint", fun
    | [.int (.ofNat m), .int (.ofNat n), .int (.ofNat s), .int (.ofNat k), .int (.ofNat t)] => do
      let (s, t) := (← segment? m n s, ← segment? m k t)
      have : Decidable (s.Disjoint t) := by unfold Segment.Disjoint; infer_instance
      some [.bits [s.Disjoint t]]
    | _ => none),
  ("option1a", fun
    | [.bits mk, .int (.ofNat n), .int (.ofNat start)] => do
      let some segment := segment? mk.length n start | some [.fail]
      output (·) ((Arrangement.option1a segment).DPK (← vector? _ mk))
    | _ => none),
  ("option1b", fun
    | [.bits mk] => do output (·) ((Arrangement.option1b kdf).DPK (← vector? mk.length mk))
    | _ => none),
  ("option2", fun
    | .bits mk :: .bits stored :: .int (.ofNat n) :: .int (.ofNat k) :: path => do
      output (·) ((Arrangement.option2 (n := n) (← path? mk.length k path) (means k) stored).DPK (← vector? _ mk))
    | _ => none),
  ("create", fun
    | .bits mk :: .bytes DPK :: .int (.ofNat k) :: path => do
      match Arrangement.create (← path? mk.length k path) (means k) (← vector? _ mk) (vector? DPK.length DPK) with
      | some (.option2 _ _ stored) => some [.bits stored]
      | _ => some [.fail]
    | _ => none),
  ("reprotect", fun
    | .bits old :: .bits new :: .bits stored :: .int (.ofNat k) :: path => do
      output id (reprotect (← path? old.length k path).key (means k) (← vector? _ old) (← vector? _ new) stored)
    | _ => none),
  ("prefix", fun
    | [.bits expected, .bits part] => some [.bits [prefixFound expected part]]
    | _ => none)]

end Run.Sp800132Second
