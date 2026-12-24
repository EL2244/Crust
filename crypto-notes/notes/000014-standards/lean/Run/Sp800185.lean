import Run.Fips202
import Standards.Sp800185.Fast
import Standards.Sp800185.Requirements

/-! A string is given as `H n`, the arguments of `h2b`, and an output as the result of `b2h`. Each vector for KMAC,
TupleHash or ParallelHash runs on the definition in terms of cSHAKE and on that of Appendix A. -/
namespace Run.Sp800185
open Standards Standards.Sp800185 Run.Fips202
set_option exponentiation.threshold 2040

def strings : List Value → Option (List Bits)
  | [] => some []
  | .bytes x :: .int (.ofNat n) :: rest => do some ((← message x n) :: (← strings rest))
  | _ => none

/-- A function of its numbers and strings. The inner `none` says that a validity condition fails. -/
abbrev Function := List Nat → List Bits → Option (Option Bits)

/-- The result of two definitions, and no result if they differ. -/
def both {L : Nat} (a b : Vector Bool L) : Option (Option Bits) := if a = b then some (some a) else none

def cshake (f : type_of% @cSHAKE128) : Function
  | [L], [X, N, S] => some (if h : _ then some (f X L N S h) else none)
  | _, _ => none

def kmac {P : Bits → Nat → Bits → Prop} [∀ K L S, Decidable (P K L S)]
    (f g : (K X : Bits) → (L : Nat) → (S : Bits) → P K L S → Vector Bool L) : Function
  | [L], [K, X, S] => if h : _ then both (f K X L S h) (g K X L S h) else some none
  | _, _ => none

/-- KMAC as the ACVP files have it for a key of `n` bits that ends within a byte: the key enters as whole bytes, with
its last bits at the top of the last byte. `e` is the encoded output length. -/
def kmacWholeBytes (cSHAKE : Function) (w : Nat) [NeZero w] : Function
  | [L, e, n], [K, X, S] =>
    if hw : _ then if hn : _ then if he : _ then
      cSHAKE [L] [bytepad (left_encode n hn ++ K) w hw ++ X ++ right_encode e he, ascii "KMAC", S]
    else none else none else none
  | _, _ => none

def tuple {P : List Bits → Nat → Bits → Prop} [∀ X L S, Decidable (P X L S)]
    (f g : (X : List Bits) → (L : Nat) → (S : Bits) → P X L S → Vector Bool L) : Function
  | [L], S :: X => if h : _ then both (f X L S h) (g X L S h) else some none
  | _, _ => none

def parallel {P : Bits → (B : Nat) → [NeZero B] → Nat → Bits → Prop} [∀ X B [NeZero B] L S, Decidable (P X B L S)]
    (f g : (X : Bits) → (B : Nat) → [NeZero B] → (L : Nat) → (S : Bits) → P X B L S → Vector Bool L) : Function
  | [L, B + 1], [X, S] => if h : _ then both (f X (B + 1) L S h) (g X (B + 1) L S h) else some none
  | [_, 0], [_, _] => some none
  | _, _ => none

def numbers : List Value → List Nat × List Value
  | .int (.ofNat n) :: rest => let (ns, rest) := numbers rest; (n :: ns, rest)
  | rest => ([], rest)

/-- `name NUMBERS STRINGS`, and `name-verify TAG NUMBERS STRINGS`, which says whether the tag is the output. -/
def plain (name : String) (f : Function) : List Op := [
  (name, fun args => do
    let (ns, rest) := numbers args
    some ((← f ns (← strings rest)).elim [.fail] output)),
  (name ++ "-verify", fun
    | tag :: args => do
      let (ns, rest) := numbers args
      some [.bits [((← f ns (← strings rest)).map output) == some [tag]]]
    | _ => none)]

/-- The Monte Carlo test of the validation system, which gives every 1000th output. `f` takes the bytes of the output
before, a length, a block size and a customization string. It gives an output and the bytes from which, with the last
16 bits of the output, the next customization string is made. -/
def monte (name : String) (f : Bytes → Nat → Nat → Bits → Option (Bits × Bytes)) : Op :=
  (name ++ "-monte", fun
    | [.bytes x, .int (.ofNat count), .int (.ofNat lo), .int (.ofNat hi), .int (.ofNat step),
        .int (.ofNat loB), .int (.ofNat hiB)] => do
      let mut (out, L, B, S, results) := (x, hi, loB, ([] : Bytes), ([] : List Value))
      for i in List.range (1000 * count) do
        let (Z, inner) ← f out L B (bitsOfBytesLsb S)
        out := bytesOfBitsLsb (← vector? (8 * (L / 8)) (Z.take (8 * (L / 8))))
        let last := (natOfBytesBE out * 2 ^ (L % 8) + natOfBitsLsb (Z.drop (8 * (L / 8)))) % 65536
        L := lo + last % (hi - lo + 1) / step * step
        B := loB + last % 256 % (hiB - loB + 1)
        S := (inner ++ (bytesBE (n := 2) (.ofNat _ last)).toList).map fun b => b % 26 + 65
        if i % 1000 = 999 then results := results ++ output Z
      return results
    | _ => none)

def left (n : Nat) (x : Bytes) : Bytes := (x ++ .replicate n 0).take n

def cshakes (name : String) (f : Function) : List Op := plain name f ++ [monte name fun x L _ S => do
  some (← ← f [L] [bitsOfBytesLsb (left 16 x), [], S], left 16 x)]

def tuples (name : String) (f : Function) : List Op := plain name f ++ [monte name fun x L _ S => do
  let w := left 36 x
  let n := w.head!.toNat / 32 % 4 + 1
  let X := (List.range n).map fun i => left (36 / n) (w.drop (36 / n * i))
  some (← ← f [L] (S :: X.map bitsOfBytesLsb), X.head!)]

def parallels (name : String) (f : Function) : List Op := plain name f ++ [monte name fun x L B S => do
  some (← ← f [L, B] [bitsOfBytesLsb (left 16 x), S], left 16 x)]

def refuse (r : Option Bits) : Option (List Value) := some [r.elim .fail .bits]

/-- `hashIntoRange` on KMAC, which takes the lengths below `2 ^ 2040`. -/
def intoRange (name : String) (f : type_of% @KMAC128) : Op :=
  (name, fun
    | .int (.ofNat (R + 1)) :: .int (.ofNat extra) :: rest => do
      let [K, X, S] ← strings rest | none
      if h : _ ∧ _ ∧ _ then
        some [.int (hashIntoRange (fun L (hL : L < 2 ^ 2040) => f K X L S ⟨h.1, hL, h.2.1⟩) (R + 1) extra h.2.2)]
      else some [.fail]
    | _ => none)

/-- A row of Table 1. -/
def equivalent {L : Nat} (name : String)
    (f : (K text S : Bits) → K.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040 → Vector Bool L) : Op :=
  ("Equivalent-" ++ name, fun args => do
    let [K, text, S] ← strings args | none
    if h : _ then some (output (f K text S h)) else some [.fail])

instance (X L) : Decidable (WholeBytes X L) := by unfold WholeBytes; infer_instance
instance {n} (f : Fin n → Byte) (g) : Decidable (PermittedImplementation f g) := by
  unfold PermittedImplementation; infer_instance
instance (N) : Decidable (RecommendedName N) := by unfold RecommendedName; infer_instance
instance (s K) : Decidable (PermittedKey s K) := by unfold PermittedKey; infer_instance
instance (a L) : Decidable (PermittedLength a L) := by unfold PermittedLength; infer_instance

def ops : List Op :=
  cshakes "cSHAKE128" (cshake @cSHAKE128) ++ cshakes "cSHAKE256" (cshake @cSHAKE256) ++
  plain "KMAC128" (kmac @KMAC128 @A.KMAC128) ++ plain "KMAC256" (kmac @KMAC256 @A.KMAC256) ++
  plain "KMACXOF128" (kmac @KMACXOF128 @A.KMACXOF128) ++ plain "KMACXOF256" (kmac @KMACXOF256 @A.KMACXOF256) ++
  plain "KMAC128-whole-bytes" (kmacWholeBytes (cshake @cSHAKE128) 168) ++
  plain "KMAC256-whole-bytes" (kmacWholeBytes (cshake @cSHAKE256) 136) ++
  tuples "TupleHash128" (tuple @TupleHash128 @A.TupleHash128) ++
  tuples "TupleHash256" (tuple @TupleHash256 @A.TupleHash256) ++
  tuples "TupleHashXOF128" (tuple @TupleHashXOF128 @A.TupleHashXOF128) ++
  tuples "TupleHashXOF256" (tuple @TupleHashXOF256 @A.TupleHashXOF256) ++
  parallels "ParallelHash128" (parallel @ParallelHash128 @A.ParallelHash128) ++
  parallels "ParallelHash256" (parallel @ParallelHash256 @A.ParallelHash256) ++
  parallels "ParallelHashXOF128" (parallel @ParallelHashXOF128 @A.ParallelHashXOF128) ++
  parallels "ParallelHashXOF256" (parallel @ParallelHashXOF256 @A.ParallelHashXOF256) ++ [
  ("enc8", fun | [.int (.ofNat i)] => refuse (if h : _ then some (enc8 i h) else none) | _ => none),
  -- The characters are given by their numbers.
  ("ascii", fun
    | [.bytes x] => refuse (if h : _ then some (ascii (.ofList (x.map fun b : Byte => .ofNat b.toNat)) h) else none)
    | _ => none),
  ("right_encode", fun | [.int (.ofNat x)] => refuse (if h : _ then some (right_encode x h) else none) | _ => none),
  ("left_encode", fun | [.int (.ofNat x)] => refuse (if h : _ then some (left_encode x h) else none) | _ => none),
  ("encode_string", fun | [.bits S] => refuse (if h : _ then some (encode_string S h) else none) | _ => none),
  ("bytepad", fun
    | [.bits X, .int (.ofNat (w + 1))] => refuse (if h : _ then some (bytepad X (w + 1) h) else none)
    | [.bits _, .int 0] => refuse none
    | _ => none),
  ("substring", fun | [.bits X, .int (.ofNat a), .int (.ofNat b)] => some [.bits (substring X a b)] | _ => none),
  ("WholeBytes", fun
    | .int (.ofNat L) :: X => do some [.bits [WholeBytes (← X.mapM fun | .bits X => some X | _ => none) L]]
    | _ => none),
  -- Both functions are given by their values, on as many inputs as the first has bytes.
  ("PermittedImplementation", fun
    | .bytes f :: g => do
      let g ← vector? f.length (← g.mapM fun | .bytes [y] => some (some y) | .fail => some none | _ => none)
      some [.bits [PermittedImplementation (fun x : Fin f.length => f[x]) fun x => g[x]]]
    | _ => none),
  equivalent "AES-CMAC" @Equivalent.AES_CMAC, equivalent "HMAC-SHA256" @Equivalent.HMAC_SHA256,
  equivalent "HMAC-SHA512" @Equivalent.HMAC_SHA512,
  ("RecommendedName", fun | [.bytes N] => some [.bits [RecommendedName (bitsOfBytesLsb N)]] | _ => none),
  ("PermittedKey", fun | [.int (.ofNat s), .bits K] => some [.bits [PermittedKey s K]] | _ => none),
  ("PermittedLength", fun
    | [.int (.ofNat L)] => some [.bits [PermittedLength false L, PermittedLength true L]]
    | _ => none),
  intoRange "hashIntoRange-KMAC128" @KMAC128, intoRange "hashIntoRange-KMAC256" @KMAC256,
  ("ceilLg", fun | [.int (.ofNat (R + 1))] => some [.int (ceilLg (R + 1))] | _ => none),
  ("bits_to_integer", fun | [.bits b] => some [.int (bits_to_integer b)] | _ => none),
  -- The hash function is SHAKE128 on the given string.
  ("hashIntoRange", fun
    | [.int (.ofNat (R + 1)), .bits X] =>
      some [.int (hashIntoRange (fun L (_ : True) => Standards.Fips202.SHAKE128 X L) (R + 1))]
    | [.int (.ofNat (R + 1)), .bits X, .int (.ofNat extra)] =>
      some [.int (hashIntoRange (fun L (_ : True) => Standards.Fips202.SHAKE128 X L) (R + 1) extra)]
    | _ => none)]

end Run.Sp800185
