import Run.Basic
import Standards.Rfc3394.Requirements

/-! Blocks are given as their bytes in order, and the initial value is the default where none is given. A length
on which an algorithm is not defined gives `fail`. -/
namespace Run.Rfc3394
open Standards Standards.Rfc3394
open Fips197 (Combination)

abbrev Keyed (α : Type) := {Nk Nr : Nat} → [Combination Nk Nr] → KEK Nk → α

def withKey {α : Type} (k : Bytes) (f : Keyed α) : Option α :=
  f (Nk := 4) <$> vector? _ k <|> f (Nk := 6) <$> vector? _ k <|> f (Nk := 8) <$> vector? _ k

def blocks (n : Nat) (x : Bytes) : Option (Vector Block64 n) :=
  if h : x.length = 8 * n then some (.ofFn fun i => first 64 (bitsOfBytesMsb (block 8 x ⟨i, by omega⟩))) else none

def showBlocks (X : List Block64) : Value := .bytes (X.flatMap fun B => bytesOfBitsMsb (n := 8) B)

def cipher (name : String) (f : Keyed (Vector Bool 128 → Vector Bool 128)) : Op :=
  (name, fun
    | [.bytes k, .bytes x] => do
      some [.bytes (bytesOfBitsMsb (n := 16) ((← withKey k f) (← vector? 128 (bitsOfBytesMsb x))))]
    | _ => none)

def op (name : String) (f : Keyed (Block64 → Bytes → Option (List Block64))) : Op :=
  let run (k : Bytes) (IV : Block64) (x : Bytes) : Option (List Value) := do
    some [((← withKey k f) IV x).elim .fail showBlocks]
  (name, fun
    | [.bytes k, .bytes x] => run k defaultIV x
    | [.bytes k, .bytes iv, .bytes x] => do run k (← vector? 64 (bitsOfBytesMsb iv)) x
    | _ => none)

def oid (name : String) (x : List Nat) : Op := (name, fun | [] => some (x.map fun i : Nat => .int i) | _ => none)

/-- Each identifier is followed by its size. -/
def sizes (name : String) (x : List (List Nat × Nat)) : Op := oid name (x.flatMap fun (id, size) => id ++ [size])

def ops : List Op := Basic.ops ++ [
  ("keyBlocks", fun
    | [.bytes x] => do
      some ((keyBlocks (n := x.length / 8) (← vector? _ (bitsOfBytesMsb x))).toList.map fun B => showBlocks [B])
    | _ => none),
  cipher "kw-AES" AES, cipher "kw-AES-1" AES_1,
  op "wrap" fun K IV x => do if h : _ then some (wrap K IV (← blocks (x.length / 8) x) h) else none,
  op "wrapIndexed" fun K IV x => do if h : _ then some (Indexed.wrap K IV (← blocks (x.length / 8) x) h) else none,
  op "unwrap" fun K IV x => do
    if h : _ then Vector.toList <$> unwrap K IV (← blocks (x.length / 8 - 1 + 1) x) h else none,
  op "unwrapIndexed" fun K IV x => do
    if h : _ then Vector.toList <$> Indexed.unwrap K IV (← blocks (x.length / 8 - 1 + 1) x) h else none,
  -- A and then R[1] to R[n].
  op "unwrapRegisters" fun K _ x => do
    if h : _ then
      let (A, R) := unwrapRegisters K (← blocks (x.length / 8 - 1 + 1) x) h
      some (A :: R.toList.tail)
    else none,
  oid "aes" aes, oid "id-aes128-wrap" id_aes128_wrap, oid "id-aes192-wrap" id_aes192_wrap,
  oid "id-aes256-wrap" id_aes256_wrap, sizes "kw-sizes" sizesOfKEK]

end Run.Rfc3394
