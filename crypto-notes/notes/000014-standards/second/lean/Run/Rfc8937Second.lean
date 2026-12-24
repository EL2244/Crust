import Run.Rfc2104
import Standards.Rfc8032
import Standards.Rfc8937Second

/-! The operations use HKDF with the hash function in their name. A draw is given as bytes, or as `fail`. -/
namespace Run.Rfc8937Second
open Standards Standards.Rfc8032 Standards.Rfc8937Second Rfc2104

def draw (L : Nat) : Value → Option (RBG L)
  | .bytes g => some <$> vector? L g
  | .fail => some none
  | _ => none

def request (Hash : Hash) {M : Nat} (h : M < Hash.max) (tag2 : Bytes) (n : Nat) : Option (Request (HKDF Hash M h)) :=
  if h' : _ ∧ (_ ∧ _) then some ⟨tag2, n, h'.1, h'.2⟩ else none

/-- Triples of a tag, a length and a draw. -/
def calls (Hash : Hash) {M : Nat} (h : M < Hash.max) :
    List Value → Option (List (Option (Request (HKDF Hash M h)) × RBG Hash.L))
  | [] => some []
  | .bytes tag2 :: .int (.ofNat n) :: g :: rest => do
    some ((request Hash h tag2 n, ← draw _ g) :: (← calls Hash h rest))
  | _ => none

/-- Quadruples of a draw of one byte, two numbers for tag1 and the key, and tag2. -/
def uses : List Value → Option (List (Use Int Int 1))
  | [] => some []
  | .bytes g :: .int tag1 :: .int sk :: .bytes tag2 :: rest => do some (⟨← vector? 1 g, tag1, sk, tag2⟩ :: (← uses rest))
  | _ => none

def holds (p : Prop) [Decidable p] : Value := .bits [decide p]
instance {run : List (Use Int Int 1)} : Decidable (Nonce run) := by unfold Nonce; infer_instance
instance {a b : List (Use Int Int 1)} : Decidable (ApartInEach a b) := by unfold ApartInEach; infer_instance
instance {a b : List (Use Int Int 1)} : Decidable (ApartInPair a b) := by unfold ApartInPair; infer_instance

def Ed25519 (sk : Vector Byte 32) (m : {m : Bytes // Ed25519.Short m}) : Bytes := Ed25519.sign .Ed25519 sk m m.2

/-- `G'` with Ed25519 for `Sig`. -/
def signed (H Hash : Hash) : List Value → Option (List Value)
  | [.bytes sk, .bytes tag1, .bytes tag2, .int (.ofNat n), g] => do
    let (sk, g) := (← vector? 32 sk, ← draw Hash.L g)
    if h : Ed25519.Short tag1 ∧ H.L < Hash.max then
      if h' : (Ed25519 sk ⟨tag1, h.1⟩).length < H.max then
        some [(do let x ← G' H Ed25519 _ sk ⟨tag1, h.1⟩ (← request Hash h.2 tag2 n) g h'; some x.toList).elim .fail .bytes]
      else none
    else none
  | _ => none

def ops : List Op :=
  family "wrapper-Ed25519-same" (fun H => signed H H) ++
  family "wrapper-Ed25519-SHA-512" (signed Fips180.SHA512.bytes) ++
  -- A signature scheme is also given by its one signature.
  family "salt" (fun H => fun
    | [.bytes σ] => some [if h : _ then .bytes (salt H (fun _ _ : Unit => σ) () () h) else .fail]
    | _ => none) ++
  family "concatenated" (fun Hash => fun
    | .bytes salt :: rest => if h : salt.length < Hash.max then do
        let calls := (← calls Hash h rest).mapM fun (r, g) => r.map (·, g)
        some [(calls.bind (concatenated _ (first salt.length salt))).elim .fail .bytes]
      else some [.fail]
    | _ => none) ++ [
  ("parts", fun
    | [.int (.ofNat n), .int (.ofNat (c + 1))] => some ((parts n (c + 1)).toList.map fun x : Nat => .int x)
    | _ => none),
  ("counter", fun
    | [.int (.ofNat L'), .int (.ofNat j)] => some [if h : _ then .bytes (counter L' ⟨j, h⟩) else .fail]
    | _ => none),
  ("nonce", fun args => do some [holds (Nonce (← uses args))]),
  ("apart", fun
    | .int (.ofNat k) :: args => do
      let run ← uses args
      some [holds (ApartInEach (run.take k) (run.drop k)), holds (ApartInPair (run.take k) (run.drop k))]
    | _ => none)]

end Run.Rfc8937Second
