import Run.Basic
import Run.Modes
import Standards.Sp80038f

/-! The cipher is AES. The first argument is 0 if the designated cipher function is the forward transformation and
1 if it is the inverse transformation. A length on which an algorithm is not defined gives `fail`. -/
namespace Run.Sp80038f
open Standards Standards.Sp80038f Run.Modes

instance : DecidablePred KW_plaintext := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred KW_ciphertext := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred KWP_plaintext := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred KWP_ciphertext := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance (x) : Decidable (PermittedKEK x) := by unfold PermittedKEK; infer_instance
instance (l x) [DecidablePred l] : Decidable (PermittedLengths l x) := by unfold PermittedLengths; infer_instance
instance (x y) : Decidable (RecommendedKWLengths x y) := by unfold RecommendedKWLengths; infer_instance
instance (x y) : Decidable (RecommendedKWPLengths x y) := by unfold RecommendedKWPLengths; infer_instance
instance (x) : Decidable (RecommendedPlaintexts x) := by unfold RecommendedPlaintexts; infer_instance
instance (x y) : Decidable (RecommendedStrength x y) := by unfold RecommendedStrength; infer_instance

def nats (x : List Value) : Option (List Nat) := x.mapM fun | .int (.ofNat n) => some n | _ => none

/-- `inv` is 1 for the algorithms that take the inverse of the designated cipher function. -/
def op (name : String) (inv : Nat) (f : (Block → Block) → Bits → Option Bits) : Op :=
  (name, fun
    | [.int (.ofNat d), .bytes k, x] => do
      let (E, D) := Designation.CIPH (← aes k) (← aesInverse k) (if d = 0 then .forward else .inverse)
      match f (if inv = 0 then E else D) (← bits x) with
      | some y => some [← like x y]
      | none => some [.fail]
    | _ => none)

def semiblocks (X : Bits) : Option (Semiblocks (X.length / 64)) := vector? _ X

def ops : List Op := Basic.ops ++ Modes.ops ++ [
  ("ICV", fun | [] => some [.bytes (bytesOfBitsMsb (n := 8) ICV1), .bytes (bytesOfBitsMsb (n := 4) ICV2)] | _ => none),
  ("kw-table", fun
    | [.int (.ofNat n)] => some [.bits [KW_plaintext n, KW_ciphertext n, KWP_plaintext n, KWP_ciphertext n]]
    | _ => none),
  ("kw-kek", fun | [.int (.ofNat n)] => some [.bits [PermittedKEK n]] | _ => none),
  ("kw-valid", fun x => do
    let x ← nats x
    some [.bits [PermittedLengths KW_plaintext x, PermittedLengths KW_ciphertext x,
      PermittedLengths KWP_plaintext x, PermittedLengths KWP_ciphertext x]]),
  -- The first `n` lengths are those of plaintexts.
  ("kw-correspond", fun x => do
    let n :: x ← nats x | none
    some [.bits [RecommendedKWLengths (x.take n) (x.drop n), RecommendedKWPLengths (x.take n) (x.drop n)]]),
  ("kw-plaintexts", fun x => do some [.bits [RecommendedPlaintexts (← x.mapM bits)]]),
  ("kw-prepend", fun
    | [.bits nonce, .bits data] => some [.bits (prepend (first nonce.length nonce) data)]
    | _ => none),
  ("kw-discard", fun
    | [.int (.ofNat s), .bits P] => if h : _ then some [.bits (discard s P h)] else some [.fail]
    | _ => none),
  ("kw-implied", fun x => do
    let [key, resistance, len] ← nats x | none
    some [.int (impliedStrength key resistance len)]),
  ("kw-strength", fun x => do
    let management :: keys ← nats x | none
    some [.bits [RecommendedStrength management keys]]),
  op "W" 0 fun E X => do if h : _ then some (W E (← semiblocks X) h) else none,
  op "W-1" 1 fun D X => do if h : _ then some (W_inv D (← semiblocks X) h) else none,
  op "KW-AE" 0 fun E X => do if h : _ then some (KW_AE E (← semiblocks X) h) else none,
  op "KW-AD" 1 fun D X => do if h : _ then Vector.toList <$> KW_AD D (← semiblocks X) h else none,
  op "KWP-AE" 0 fun E X => if h : _ then some (KWP_AE E X h) else none,
  op "KWP-AD" 1 fun D X => do if h : _ then KWP_AD D (← semiblocks X) h else none]

end Run.Sp80038f
