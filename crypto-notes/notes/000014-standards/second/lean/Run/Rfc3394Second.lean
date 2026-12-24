import Run.Value
import Standards.Rfc3394Second

/-! Sequences of 64-bit values are given as bytes. An input with too few values, or that ends within one, gives
`fail`. Each name begins with `second.`. -/
namespace Run.Rfc3394Second
open Standards Standards.Rfc3394Second Fips197

abbrev Keyed (α : Type) := {Nk Nr : Nat} → [Combination Nk Nr] → Vector Byte (4 * Nk) → α

def keyed {α : Type} (key : Bytes) (f : Keyed α) : Option α :=
  f (Nk := 4) <$> vector? 16 key <|> f (Nk := 6) <$> vector? 24 key <|> f (Nk := 8) <$> vector? 32 key

def value (w : Nat) (x : Bytes) : BitVec w := .ofNat w (natOfBytesBE x)
def values (x : Bytes) : Option (List (BitVec 64)) :=
  if x.length % 8 = 0 then some ((List.finRange _).map fun i => value 64 (block 8 x i)) else none
def bytes (x : List (BitVec 64)) : Value := .bytes (x.flatMap fun v => bytesBE (n := 8) v)

/-- An operation on a key and at least `least + extra` values. -/
def onValues (least extra : Nat) (key x : Bytes)
    (f : Keyed ((n : Nat) → Vector (BitVec 64) (n + extra) → least ≤ n → List Value)) : Option (List Value) := do
  let some X := values x | some [.fail]
  if h : least ≤ X.length - extra then some ((← keyed key f) _ (← vector? _ X) h) else some [.fail]

def result {n : Nat} : Option (Vector (BitVec 64) n) → List Value
  | some P => [bytes P]
  | none => [.fail]

def pair {n : Nat} (AR : BitVec 64 × Vector (BitVec 64) (n + 1)) : List Value := [bytes [AR.1], bytes (plaintext AR.2)]

def ops : List Op := List.map (fun ((name, f) : Op) => ("second." ++ name, f)) [
  ("AES", fun
    | [.bytes k, .bytes w] => do some [.bytes (bytesBE (n := 16) (← keyed k fun K => AES K (value 128 w)))]
    | _ => none),
  ("AES-1", fun
    | [.bytes k, .bytes w] => do some [.bytes (bytesBE (n := 16) (← keyed k fun K => AES' K (value 128 w)))]
    | _ => none),
  ("MSB-LSB", fun
    | [.int (.ofNat j), .int (.ofNat w), .int (.ofNat v)] =>
      if h : j ≤ w then some [.int (MSB j (.ofNat w v)).toNat, .int (LSB j (.ofNat w v)).toNat] else none
    | _ => none),
  ("wrap", fun
    | [.bytes k, .bytes p] => onValues 2 0 k p fun K _ P h => [bytes (wrap K P (_h := h))]
    | [.bytes k, .bytes p, .bytes iv] => onValues 2 0 k p fun K _ P h => [bytes (wrap K P (value 64 iv) h)]
    | _ => none),
  ("Indexed.wrap", fun
    | [.bytes k, .bytes p] => onValues 2 0 k p fun K _ P h => [bytes (Indexed.wrap K P (_h := h))]
    | [.bytes k, .bytes p, .bytes iv] => onValues 2 0 k p fun K _ P h => [bytes (Indexed.wrap K P (value 64 iv) h)]
    | _ => none),
  ("unwrap", fun
    | [.bytes k, .bytes c] => onValues 2 1 k c fun K _ C h => result (unwrap K C (_h := h))
    | [.bytes k, .bytes c, .bytes iv] => onValues 2 1 k c fun K _ C h => result (unwrap K C (value 64 iv) h)
    | _ => none),
  ("Indexed.unwrap", fun
    | [.bytes k, .bytes c] => onValues 2 1 k c fun K _ C h => result (Indexed.unwrap K C (_h := h))
    | [.bytes k, .bytes c, .bytes iv] => onValues 2 1 k c fun K _ C h => result (Indexed.unwrap K C (value 64 iv) h)
    | _ => none),
  ("registers", fun
    | [.bytes k, .bytes c] => onValues 2 1 k c fun K _ C h => pair (registers K C h)
    | _ => none),
  ("Indexed.registers", fun
    | [.bytes k, .bytes c] => onValues 2 1 k c fun K _ C h => pair (Indexed.registers K C h)
    | _ => none),
  ("id-wrap", fun
    | [.int 128] => some (id_aes128_wrap.map fun a : Nat => .int a)
    | [.int 192] => some (id_aes192_wrap.map fun a : Nat => .int a)
    | [.int 256] => some (id_aes256_wrap.map fun a : Nat => .int a)
    | _ => none)]

end Run.Rfc3394Second
