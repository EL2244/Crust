import Run.Fips198
import Run.Sp80090a
import Standards.Rfc5116
import Standards.Sp800108
import Standards.Sp800132

/-! A string may be given as bits or as bytes, and a result is given as bytes, the last one filled with zeros. For 5.4,
the KDF is that of SP 800-108 in counter mode with HMAC-SHA-256, and the means of protection is GCM with AES-128. -/
namespace Run.Sp800132
open Standards Standards.Fips180 Standards.Fips202 Standards.Sp800132
open Run.Fips180 (output)
open Run.Fips198 (small)
open Run.Modes (bits)
open Run.Sp80090a (sha3)

instance (C) : Decidable (RecommendedCount C) := by unfold RecommendedCount; infer_instance
instance (x) : Decidable (NonOverlapping x) := by unfold NonOverlapping; infer_instance
instance (P K) : Decidable (PermittedKey P K) := by unfold PermittedKey; infer_instance
instance (S rv) : Decidable (PermittedSalt S rv) := by unfold PermittedSalt; infer_instance
instance (a b c d) : Decidable (PermittedRenewal a b c d) := by unfold PermittedRenewal; infer_instance

def family {B L : Nat} [NeZero (8 * L)] (name : String) (H : Standards.Fips198.HashFunction B L) : List Op := [
  ("T-" ++ name, fun
    | [P, S, .int (.ofNat C), .int (.ofNat i)] => do
      let (P, S) := (← bits P, ← bits S)
      some [if h : _ then output (T (@H) P S C i h) else .fail]
    | _ => none),
  ("PBKDF-" ++ name, fun
    | [P, S, .int (.ofNat C), .int (.ofNat kLen)] => do
      let (P, S) := (← bits P, ← bits S)
      some [if h : _ ∧ _ then (PBKDF (@H) C P S kLen h.1 h.2).elim .fail (output ·) else .int (-1)]
    | _ => none)]

open Standards.Sp800108 in
def kdf {m n : Nat} (Label : Bits) : KDF m n := fun K =>
  if h : _ ∧ _ then CounterMode.KDF (HMAC (B := 64) (L := 32) bitsMsb @SHA256 (by decide)) printed {r := 32} ⟨K, h.1⟩
    ⟨Label, [], bitsMsb (.ofNat 32 n)⟩ n h.2 else none

def gcm (IV A : Bytes) : Protection 128 (Bits × Bits) :=
  GCM (fun K => onBits (n := 16) (Fips197.AES_128 · (bytesOfBitsMsb K))) Rfc5116.lengthsGCM 128
    (bitsOfBytesMsb IV) (bitsOfBytesMsb A)

def key (K : Bytes) : Option (Vector Bool 128) := vector? 128 (bitsOfBytesMsb K)

def result {n : Nat} (x : Option (Vector Bool n)) : Option (List Value) := some [x.elim .fail (.bits ·)]

def pair (x : Option (Bits × Bits)) : Option (List Value) := some (x.elim [.fail] fun (C, T) => [output C, output T])

def ops : List Op :=
  family (B := 64) (L := 20) "SHA-1" @SHA1 ++ family (B := 64) (L := 28) "SHA-224" @SHA224 ++
  family (B := 64) (L := 32) "SHA-256" @SHA256 ++ family (B := 128) (L := 48) "SHA-384" @SHA384 ++
  family (B := 128) (L := 64) "SHA-512" @SHA512 ++ family (B := 128) (L := 28) "SHA-512/224" @SHA512_224 ++
  family (B := 128) (L := 32) "SHA-512/256" @SHA512_256 ++
  family "SHA3-224" (@sha3 144 28 SHA3_224) ++ family "SHA3-256" (@sha3 136 32 SHA3_256) ++
  family "SHA3-384" (@sha3 104 48 SHA3_384) ++ family "SHA3-512" (@sha3 72 64 SHA3_512) ++
  family "small-8-3" (@small 8 3) ++ family "small-8-8" (@small 8 8) ++ family "small-8-9" (@small 8 9) ++ [
  ("Int", fun | [.int (.ofNat i)] => some [if h : _ then .bits (Sp800132.Int i h) else .fail] | _ => none),
  -- The purpose, if any, the length of rv in bytes, and rv.
  ("salt", fun args => do
    let rv :: .int (.ofNat n) :: purpose := args.reverse | none
    let rv : RBG n ← match rv with | .bytes x => some <$> vector? n x | _ => some none
    if h : _ then match purpose with
      | [] => some [(salt (rv := rv) (_h := h)).elim .fail .bits]
      | [.bits purpose] => some [(salt purpose rv h).elim .fail .bits]
      | _ => none
    else some [.int (-1)]),
  ("count", fun | [.int (.ofNat C)] => some [.bits [RecommendedCount C]] | _ => none),
  ("high-count", fun | [] => some [.int highCount] | _ => none),
  ("segments", fun | [.bytes x, .bytes y] => some [.bits [NonOverlapping (x.zipWith (·.toNat, ·.toNat) y)]] | _ => none),
  ("key", fun | [.bits P, .bits K] => some [.bits [PermittedKey P K]] | _ => none),
  ("any-salt", fun | [S, rv] => do some [.bits [PermittedSalt (← bits S) (← bits rv)]] | _ => none),
  ("renewal", fun | [.bits P, .bits P', .bits K, .bits K'] => some [.bits [PermittedRenewal P P' K K']] | _ => none),
  ("segment", fun
    | [.int (.ofNat start), .int (.ofNat n), .bits X] => result (if h : _ then some (segment start n X h) else none)
    | _ => none),
  ("Option1a", fun
    | [.bits mk, .int (.ofNat start), .int (.ofNat n)] => do
      let mk ← vector? mk.length mk
      result (if h : _ then some (Option1a mk start n h) else none)
    | _ => none),
  ("Option1b", fun
    | [.bytes Label, .bytes mk, .int (.ofNat n)] => do
      result (Option1b (n := n) (kdf (bitsOfBytesMsb Label)) (← vector? (8 * mk.length) (bitsOfBytesMsb mk)))
    | _ => none),
  ("prepend", fun | [.bits value, .bits X] => do some [.bits (prepend (← vector? value.length value) X)] | _ => none),
  ("check", fun
    | [.bits value, .bits part] => do
      let value ← vector? value.length value
      some [if h : _ then .int (check value part h).toNat else .fail]
    | _ => none),
  ("reprotect", fun
    | [.bytes IV, .bytes A, .bytes IV', .bytes A', .bytes K, .bytes K', C, T] => do
      pair (reprotect (gcm IV A) (gcm IV' A') (← key K) (← key K') (← bits C, ← bits T))
    | _ => none),
  ("Option2a", fun
    | [.bits mk, .int (.ofNat start), .int (.ofNat n)] => do
      let mk ← vector? mk.length mk
      result (if h : _ then some (Option2a mk start n h) else none)
    | _ => none),
  ("Option2b", fun
    | [.bytes Label, .bits mk, .int (.ofNat start), .int (.ofNat m), .int (.ofNat k), .int (.ofNat start'),
        .int (.ofNat n)] => do
      let mk ← vector? mk.length mk
      if h : _ then result (Option2b (m := m) (k := k) (kdf (bitsOfBytesMsb Label)) mk start start' n h)
      else some [.int (-1)]
    | _ => none),
  ("protectDPK", fun
    | [.bytes IV, .bytes A, .bytes K, .bytes DPK] => do
      pair (protectDPK (gcm IV A) (← key K) (vector? DPK.length DPK))
    | [.bytes IV, .bytes A, .bytes K, .fail] => do pair (protectDPK (k := 16) (gcm IV A) (← key K) none)
    | _ => none),
  ("recoverDPK", fun
    | [.bytes IV, .bytes A, .bytes K, C, T, .int (.ofNat k)] => do
      result (recoverDPK (gcm IV A) (← key K) (← bits C, ← bits T) k)
    | _ => none)]

end Run.Sp800132
