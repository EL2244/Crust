import Run.Basic
import Standards.Fips197.Fast
import Standards.Sp80038gSecond

/-! The cipher is AES. The modes take the key, the tweak, the parameters and the numerals, and give `fail` where
a requirement is not met. Each name begins with `second.`. -/
namespace Run.Sp80038gSecond
open Standards Standards.Sp80038gSecond
open Fips197 hiding Block

/-- A power of 2 or more reaches `2^k` by the exponent `k`, so greater exponents need not be computed. -/
theorem le_pow {a r e : Nat} (k : Nat) (hr : 2 ≤ r) (h : a ≤ r ^ min e k) : a ≤ r ^ e :=
  Nat.le_trans h (Nat.pow_le_pow_right (by omega) (Nat.min_le_left ..))

def format (radix minlen maxlen : Nat) : Option Format :=
  if h : (2 ≤ radix ∧ radix ≤ 2 ^ 16) ∧ 100 ≤ radix ^ min minlen 7 ∧ 2 ≤ minlen ∧ minlen ≤ maxlen then
    some ⟨radix, minlen, maxlen, h.1, le_pow 7 h.1.1 h.2.1, h.2.2⟩
  else none

def ff1 (radix minlen maxlen maxTlen : Nat) : Option FF1.Parameters := do
  let f ← format radix minlen maxlen
  if h : f.maxlen < 2 ^ 32 then some ⟨f, maxTlen, h⟩ else none

def ff3 (radix minlen maxlen : Nat) : Option FF3.Parameters := do
  let f ← format radix minlen maxlen
  if 192 < f.maxlen then none else if h : f.radix ^ ceilDiv f.maxlen 2 ≤ 2 ^ 96 then some ⟨f, h⟩ else none

instance (f : Format) (n : Nat) : Decidable (f.Supports n) := inferInstanceAs (Decidable (_ ∧ _))
instance (p : FF1.Parameters) (n t : Nat) : Decidable (p.Accepts n t) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def numerals (radix : Nat) (X : List Value) : Option (List (Fin radix)) :=
  X.mapM fun | .int (.ofNat x) => if h : x < radix then some ⟨x, h⟩ else none | _ => none

def values {radix : Nat} (X : List (Fin radix)) : List Value := X.map (.int ·.val)

def whole {α : Type} (X : List α) : Vector α X.length := ⟨X.toArray, by simp⟩

/-- AES as a function of keys of `s` bytes. -/
def aes : (s : Nat) → Option (Vector Byte s → Block → Block)
  | 16 => some fun k x => AES_128 x k
  | 24 => some fun k x => AES_192 x k
  | 32 => some fun k x => AES_256 x k
  | _ => none

def refusing (result : Option (List Value)) : Option (List Value) := result <|> some [.fail]

def FF1op (name : String) (decrypts : Bool) : Op := (name, fun
  | .bytes K :: .bytes T :: .int (.ofNat r) :: .int (.ofNat lo) :: .int (.ofNat hi) :: .int (.ofNat maxT) :: X =>
    refusing do
      let p ← ff1 r lo hi maxT
      let X ← numerals p.radix X
      let E := (← aes K.length) (whole K)
      if h : p.Accepts X.length T.length then
        let (T, X) := (whole T, whole X)
        some (values (Vector.toList (if decrypts then FF1.Decrypt E p T X else FF1.Encrypt E p T X)))
      else none
  | _ => none)

def FF3op (name : String) (decrypts : Bool) : Op := (name, fun
  | .bytes K :: .bytes T :: .int (.ofNat r) :: .int (.ofNat lo) :: .int (.ofNat hi) :: X =>
    refusing do
      let p ← ff3 r lo hi
      let X ← numerals p.radix X
      let (E, T) := (← aes K.length, ← vector? 8 T)
      if h : p.Supports X.length then
        let (K, X) := (whole K, whole X)
        some (values (Vector.toList (if decrypts then FF3.Decrypt E K p T X else FF3.Encrypt E K p T X)))
      else none
  | _ => none)

def ops : List Op := Basic.ops ++ [
  FF1op "second.FF1.Encrypt" false, FF1op "second.FF1.Decrypt" true,
  FF3op "second.FF3.Encrypt" false, FF3op "second.FF3.Decrypt" true,
  ("second.NUMradix", fun
    | .int (.ofNat r) :: X => do some [.int (NUM_radix (whole (← numerals r X))).val]
    | _ => none),
  ("second.NUM", fun | [.bytes X] => some [.int (NUM (whole X)).val] | _ => none),
  ("second.STR", fun
    | [.int (.ofNat (r + 1)), .int (.ofNat m), .int (.ofNat x)] =>
      if h : x < (r + 1) ^ m then some (values (STR m ⟨x, h⟩).toList) else some [.fail]
    | _ => none),
  ("second.bytes", fun
    | [.int (.ofNat s), .int (.ofNat x)] =>
      if h : x < 256 ^ s then some [.bytes (Order.decreasing.bytes s ⟨x, h⟩)] else some [.fail]
    | _ => none),
  ("second.REV", fun
    | .int (.ofNat r) :: X => do some (values (REV (whole (← numerals r X))).toList)
    | _ => none),
  ("second.REVB", fun | [.bytes X] => some [.bytes (REVB (whole X))] | _ => none),
  ("second.PRF", fun
    | .bytes K :: X => do
      some [.bytes (PRF ((← aes K.length) (whole K)) (← X.mapM fun | .bytes x => vector? 16 x | _ => none))]
    | _ => none),
  ("second.b-d", fun
    | [.int (.ofNat r), .int (.ofNat v)] => some [.int (FF1.b r v), .int (FF1.d (FF1.b r v))]
    | _ => none),
  -- Whether FF1 and FF3 allow the parameters, and whether A recommends them.
  ("second.parameters", fun
    | [.int (.ofNat r), .int (.ofNat lo), .int (.ofNat hi)] =>
      some [.bits [(ff1 r lo hi 0).isSome, (ff3 r lo hi).isSome,
        (format r lo hi).any fun f => @decide f.Recommended (Nat.decLe ..)]]
    | _ => none)]

end Run.Sp80038gSecond
