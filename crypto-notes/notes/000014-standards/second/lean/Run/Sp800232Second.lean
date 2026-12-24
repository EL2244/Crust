import Run.Value
import Standards.Sp800232Second

/-! A string is given as bits, or as bytes and the number of their bits to take, in the order of A.1. A result is
its bits filled up with zeros to whole bytes. Arguments outside a domain give `fail`. Each name begins with
`second.`. -/
namespace Run.Sp800232Second
open Standards Standards.Sp800232Second

def bits (x : Bytes) (n : Nat) : Option Bits :=
  if h : n ≤ 8 * x.length then some (first n (bitsOfBytesLsb x)) else none

def fixed (n : Nat) (x : Bytes) : Option (Vector Bool n) := vector? n (bitsOfBytesLsb x)

def bytes (X : Bits) : Value :=
  .bytes (bytesOfBitsLsb (first (8 * ceilDiv X.length 8) (X ++ zeros 7) (by simp [ceilDiv]; omega)))

def words (x : Bytes) : Option Words := load <$> vector? 40 x

def onWords (name : String) (f : Words → Words) : Op :=
  (name, fun | [.bytes x] => do some [.bytes (write (f (← words x)))] | _ => none)

/-- Encryption with the tag cut to `lam` bits, and decryption, for keys of `k` bits. -/
def aead (enc dec : String) (k : Nat)
    (e : Vector Bool k → Vector Bool 128 → Bits → (P : Bits) → Vector Bool P.length × Vector Bool 128)
    (d : {lam : Nat} → Vector Bool k → Vector Bool 128 → Bits → (C : Bits) → Vector Bool lam → IsTagLength lam →
      Option (Vector Bool C.length)) : List Op := [
  (enc, fun
    | [.bytes K, .bytes N, .bytes A, .int (.ofNat a), .bytes P, .int (.ofNat p), .int (.ofNat lam)] => do
      let (C, T) := e (← fixed k K) (← fixed 128 N) (← bits A a) (← bits P p)
      if h : _ then some [bytes C, bytes (truncate T lam h)] else some [.fail]
    | _ => none),
  (dec, fun
    | [.bytes K, .bytes N, .bytes A, .int (.ofNat a), .bytes C, .int (.ofNat c), .bytes T, .int (.ofNat lam)] => do
      let T ← vector? lam (← bits T lam)
      if h : _ then
        match d (← fixed k K) (← fixed 128 N) (← bits A a) (← bits C c) T h with
        | some P => some [bytes P]
        | none => some [.fail]
      else some [.fail]
    | _ => none)]

def ops : List Op := List.map (fun (name, f) => ("second." ++ name, f)) <|
  aead "enc" "dec" 128 Ascon_AEAD128.enc @Ascon_AEAD128.dec ++ aead "E" "D" 256 E @D ++ [
  ("Hash256", fun
    | [.bytes M, .int (.ofNat m)] => do some [bytes (Ascon_Hash256 (← bits M m))]
    | _ => none),
  ("XOF128", fun
    | [.bytes M, .int (.ofNat m), .int (.ofNat L)] => do
      if h : _ then some [bytes (Ascon_XOF128 (← bits M m) L h)] else some [.fail]
    | _ => none),
  ("CXOF128", fun
    | [.bytes M, .int (.ofNat m), .int (.ofNat L), .bytes Z, .int (.ofNat z)] => do
      let Z ← bits Z z
      if h : _ then some [bytes (Ascon_CXOF128 (← bits M m) L Z h)] else some [.fail]
    | _ => none),
  ("Ascon-p", fun
    | [.int (.ofNat rnd), .bytes S] => do
      if h : _ then some [bytes (Ascon_p rnd (← fixed 320 S) h)] else some [.fail]
    | _ => none),
  ("c", fun
    | [.int (.ofNat rnd), .int (.ofNat i)] =>
      if h : i < rnd ∧ rnd ≤ 16 then some [.int (c rnd ⟨i, h.1⟩ h.2).toNat] else some [.fail]
    | _ => none),
  ("SBOX", fun | [.bits x] => do some [.bits (SBOX (← vector? 5 x))] | _ => none),
  onWords "p_S" p_S, onWords "p_L" p_L, onWords "separate" separate,
  ("parse", fun
    | [.bits X, .int (.ofNat (r + 1))] =>
      let (Y, Y') := parse X (r + 1)
      some (Y.toList.map (.bits ·.toList) ++ [.bits Y'])
    | _ => none),
  ("pad", fun | [.bits X, .int (.ofNat (r + 1))] => some [.bits (pad X (r + 1))] | _ => none),
  ("sub", fun
    | [.bits X, .int (.ofNat i), .int j] =>
      if h : j < X.length then some [.bits (sub X i j ⟨h, rfl⟩)] else some [.fail]
    | _ => none),
  ("assign", fun
    | [.bytes S, .int (.ofNat i), .int j, .bits Y] => do
      if h : _ then some [bytes (assign (← fixed 320 S) i j (first Y.length Y) h)] else some [.fail]
    | _ => none),
  ("int64", fun
    | [.int (.ofNat x)] => if h : _ then some [.bits (int64 x h)] else some [.fail]
    | _ => none),
  -- The three forms of Figure 10.
  ("load", fun | [.bytes x] => do some ((← words x).toList.map (.int ·.toNat)) | _ => none),
  ("toState", fun | [.bytes x] => do some [.bits (toState (← words x))] | _ => none),
  ("toWords", fun | [.bits x] => do some ((toWords (← vector? 320 x)).toList.map (.int ·.toNat)) | _ => none),
  ("padWord", fun
    | [.int (.ofNat x), .int (.ofNat n)] =>
      if h : n < 8 then some [.int (padWord (.ofNat 64 x) ⟨n, h⟩).toNat] else some [.fail]
    | _ => none),
  ("IV", fun
    | [] => some ([Ascon_AEAD128.IV, Ascon_Hash256.IV, Ascon_XOF128.IV, Ascon_CXOF128.IV].map fun X => .int (word X).toNat)
    | [.int (.ofNat v), .int (.ofNat a), .int (.ofNat b), .int (.ofNat t), .int (.ofNat r8)] =>
      some [.bits (IV (.ofNat _ v) (.ofNat _ a) (.ofNat _ b) (.ofNat _ t) (.ofNat _ r8))]
    | _ => none)]

end Run.Sp800232Second
