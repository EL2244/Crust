import Run.Basic
import Standards.Fips197.Fast
import Standards.Fips197.Requirements

/-! A state is given as the block that is copied to it, and an array of words as its bytes in order. -/
namespace Run.Fips197
open Standards Standards.Fips197

def words (n : Nat) (x : Bytes) : Option (Vector Word n) := do
  let x ← vector? (4 * n) x
  some (.ofFn fun i => four x (4 * i))

def showWords {n : Nat} (w : Vector Word n) : List Value := [.bytes w.flatten]

def onByte (name : String) (f : Byte → Byte) : Op := (name, fun | [.bytes [b]] => some [.bytes [f b]] | _ => none)

def onWord (name : String) (f : Word → Word) : Op :=
  (name, fun | [.bytes x] => do some [.bytes (f (← vector? 4 x))] | _ => none)

def onState (name : String) (f : State → State) : Op :=
  (name, fun | [.bytes x] => do some [.bytes (toBlock (f (toState (← vector? 16 x))))] | _ => none)

def cipher (name : String) (f : Block → (Nr : Nat) → Schedule Nr → Block) : Op :=
  (name, fun
    | [.bytes x, .int (.ofNat Nr), .bytes w] => do some [.bytes (f (← vector? 16 x) Nr (← words _ w))]
    | _ => none)

def expansion (name : String)
    (f : (Nk : Nat) → {Nr : Nat} → [Combination Nk Nr] → Vector Byte (4 * Nk) → Schedule Nr) : Op :=
  (name, fun
    | [.bytes key] => showWords <$> f 4 <$> vector? _ key <|> showWords <$> f 6 <$> vector? _ key
        <|> showWords <$> f 8 <$> vector? _ key
    | _ => none)

/-- Each block of the message in turn, which is how the validation system's files test the cipher. -/
def blocks {k : Nat} (name : String) (f : Block → Vector Byte k → Block) : Op :=
  (name, fun
    | [.bytes key, .bytes x] => do
      let key ← vector? k key
      if x.length % 16 ≠ 0 then none
      some [.bytes ((List.finRange _).flatMap fun i => f (block 16 x i) key)]
    | _ => none)

/-- The Monte Carlo test of the validation system: the block is replaced 1000 times. -/
def monte {k : Nat} (name : String) (f : Block → Vector Byte k → Block) : Op :=
  (name ++ "-monte", fun
    | [.bytes key, .bytes x] => do
      let key ← vector? k key
      let y : Block := Nat.repeat (f · key) 1000 (← vector? 16 x)
      some [.bytes y]
    | _ => none)

instance (x) : Decidable (PermittedSupport x) := by unfold PermittedSupport; infer_instance

def ops : List Op := Basic.ops ++ [
  ("aes-support", fun x => do some [.bits [PermittedSupport (← x.mapM fun | .int (.ofNat n) => some n | _ => none)]]),
  ("aes-byte", fun | [.bits x] => do some [.bytes [byte (← vector? 8 x)]] | _ => none),
  -- The rows of the state, and then its columns.
  ("aes-state", fun
    | [.bytes x] => do
      let s := toState (← vector? 16 x)
      some (showWords s ++ showWords (columns s))
    | _ => none),
  ("aes-setFour", fun
    | [.bytes u, .int (.ofNat i), .bytes v] => do
      if h : _ then some (showWords (setFour (← words (u.length / 4) u) i (← words 4 v) h)) else none
    | _ => none),
  ("aes-m", fun | [] => some [.bits (bitsMsb m)] | _ => none),
  ("aes-mul", fun | [.bytes [b], .bytes [c]] => some [.bytes [b • c]] | _ => none),
  ("aes-pow", fun | [.bytes [b], .int (.ofNat n)] => some [.bytes [pow b n]] | _ => none),
  ("aes-inverse", fun | [.bytes [b]] => if h : _ then some [.bytes [inverse b h]] else some [.fail] | _ => none),
  ("aes-mulWord", fun
    | [.bytes a, .bytes b] => do some [.bytes (mulWord (← vector? 4 a) (← vector? 4 b))]
    | _ => none),
  onByte "XTIMES" XTIMES, onByte "SBOX" SBOX, onByte "INVSBOX" INVSBOX,
  onWord "ROTWORD" ROTWORD, onWord "SUBWORD" SUBWORD,
  onState "SUBBYTES" SUBBYTES, onState "SHIFTROWS" SHIFTROWS, onState "MIXCOLUMNS" MIXCOLUMNS,
  onState "INVSUBBYTES" INVSUBBYTES, onState "INVSHIFTROWS" INVSHIFTROWS, onState "INVMIXCOLUMNS" INVMIXCOLUMNS,
  ("ADDROUNDKEY", fun
    | [.bytes x, .bytes k] => do some [.bytes (toBlock (ADDROUNDKEY (toState (← vector? 16 x)) (← words 4 k)))]
    | _ => none),
  ("Rcon", fun | [.int (.ofNat j)] => if h : _ then some [.bytes (Rcon j h)] else some [.fail] | _ => none),
  -- Whether (Nk, Nr) is in Table 3.
  ("aes-combination", fun
    | [.int (.ofNat Nk), .int (.ofNat Nr)] =>
      have : Decidable (Combination Nk Nr) := decidable_of_iff _ ⟨Combination.mk, fun h => h.mem⟩
      some [.bits [decide (Combination Nk Nr)]]
    | _ => none),
  cipher "CIPHER" CIPHER, cipher "INVCIPHER" INVCIPHER, cipher "EQINVCIPHER" EQINVCIPHER,
  expansion "KEYEXPANSION" KEYEXPANSION, expansion "KEYEXPANSIONEIC" KEYEXPANSIONEIC,
  blocks "AES-128" AES_128, blocks "AES-192" AES_192, blocks "AES-256" AES_256,
  blocks "INVAES-128" INVAES_128, blocks "INVAES-192" INVAES_192, blocks "INVAES-256" INVAES_256,
  monte "AES-128" AES_128, monte "AES-192" AES_192, monte "AES-256" AES_256,
  monte "INVAES-128" INVAES_128, monte "INVAES-192" INVAES_192, monte "INVAES-256" INVAES_256,
  blocks (k := 16) "EQINVAES-128" fun x key => EQINVCIPHER x 10 (KEYEXPANSIONEIC 4 key),
  blocks (k := 24) "EQINVAES-192" fun x key => EQINVCIPHER x 12 (KEYEXPANSIONEIC 6 key),
  blocks (k := 32) "EQINVAES-256" fun x key => EQINVCIPHER x 14 (KEYEXPANSIONEIC 8 key)]

end Run.Fips197
