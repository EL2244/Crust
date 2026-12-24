import Run.Fips202
import Standards.Sp800185Second.Fast

/-! A string is given as bits, or as `H n`, the arguments of `h2b`, and an output as the result of `b2h`. The numbers
come first. KMAC, TupleHash and ParallelHash run the definitions of the body and of Appendix A, which must agree. Each name begins with `second.`. -/
namespace Run.Sp800185Second
open Standards Standards.Sp800185Second Run.Fips202

def strings : List Value → Option (List Bits)
  | [] => some []
  | .bits x :: r => (x :: ·) <$> strings r
  | .bytes x :: .int (.ofNat n) :: r => do (← message x n) :: (← strings r)
  | _ => none

/-- A function on numbers and strings. The inner `none` is a refusal. -/
abbrev Fn := List Nat → List Bits → Option (Option Bits)

def given {p : Prop} [Decidable p] (f : p → Bits) : Option (Option Bits) := some (if h : p then some (f h) else none)

/-- The common result of two functions. -/
def both {p : Prop} [Decidable p] (f g : p → Bits) : Option (Option Bits) :=
  let x := given f; if x = given g then x else none

def numbers : List Value → List Nat × List Value
  | .int (.ofNat n) :: r => (n :: (numbers r).1, (numbers r).2)
  | r => ([], r)

def apply (f : Fn) (args : List Value) : Option (Option Bits) := do f (numbers args).1 (← strings (numbers args).2)

/-- The result is shown in bits. -/
def plain (name : String) (f : Fn) : Op :=
  (name, fun args => do match ← apply f args with | some x => some [.bits x] | none => some [.fail])

/-- The whole bytes of a string. -/
def bytes (x : Bits) : Bytes := bytesOfBitsLsb (first (8 * (x.length / 8)) x)

/-- The Monte Carlo tests of the validation system. Each input comes from the first bytes of the output before,
and the length, the block size and the customization string from its last 16 bits, where the system reverses
the bits of each byte. `input` gives the arguments and the string that the customization begins with. -/
def monte (f : Fn) (input : Bytes → Nat → Nat → Bits → List Nat × List Bits × Bytes) (lo hi step : Nat) :
    Nat → Bits → Nat → Nat → Bits → Option Bits
  | 0, out, _, _, _ => some out
  | i + 1, out, L, last, S => do
    let (ns, xs, head) := input (bytes out) L last S
    let out ← (← f ns xs)
    let whole := out.length / 8 * 8
    let view := bitsOfBytesMsb (bytes out) ++ (out.drop whole).reverse
    let last := natOfBitsMsb (view.drop (view.length - 16))
    let S := (head ++ [BitVec.ofNat 8 (last / 256), BitVec.ofNat 8 last]).map fun b => b % 26 + 65
    monte f input lo hi step i out (lo + last % (hi - lo + 1) / step * step) last (bitsOfBytesLsb S)

/-- The function, a check of a given output, and the output after `n` steps of the Monte Carlo test. -/
def hash (name : String) (f : Fn)
    (input : List Nat → Bytes → Nat → Nat → Bits → List Nat × List Bits × Bytes := fun _ _ _ _ _ => default) : List Op := [
  (name, fun args => do match ← apply f args with | some x => output x | none => some [.fail]),
  (name ++ "-verify", fun
    | .bytes tag :: args => do some [.bits [output (← (← apply f args)) == [.bytes tag]]]
    | _ => none),
  (name ++ "-monte", fun args => do
    let (n :: lo :: hi :: step :: more, [.bytes seed]) := numbers args | none
    output (← monte f (input more) lo hi step n (bitsOfBytesLsb seed) hi 0 []))]

def left (n : Nat) (x : Bytes) : Bytes := (x ++ .replicate n 0).take n

def cshake (name : String) (f : (X : Bits) → (L : Nat) → (N S : Bits) → Valid N.length ∧ Valid S.length → Vector Bool L) :=
  hash name (fun | [L], [X, N, S] => given (f X L N S ·) | _, _ => none) fun _ out L _ S =>
    ([L], [bitsOfBytesLsb (left 16 out), [], S], left 16 out)

def kmac {p : Bits → Nat → Bits → Prop} [∀ K L S, Decidable (p K L S)] (name : String)
    (f g : (K X : Bits) → (L : Nat) → (S : Bits) → p K L S → Vector Bool L) :=
  hash name fun | [L], [K, X, S] => both (f K X L S ·) (g K X L S ·) | _, _ => none

def tuple {p : List Bits → Nat → Bits → Prop} [∀ X L S, Decidable (p X L S)] (name : String)
    (f g : (X : List Bits) → (L : Nat) → (S : Bits) → p X L S → Vector Bool L) :=
  hash name (fun | [L], S :: X => both (f X L S ·) (g X L S ·) | _, _ => none) fun _ out L _ S =>
    let w := left 36 out
    let n := natOfBytesBE (w.take 1) / 32 % 4 + 1
    ([L], S :: (List.range n).map fun k => bitsOfBytesLsb ((w.drop (k * (36 / n))).take (36 / n)), w.take (36 / n))

def parallel {p : Bits → (B : Nat) → [NeZero B] → Nat → Bits → Prop}
    [∀ X B [NeZero B] L S, Decidable (p X B L S)] (name : String)
    (f g : (X : Bits) → (B : Nat) → [NeZero B] → (L : Nat) → (S : Bits) → p X B L S → Vector Bool L) :=
  hash name (fun
    | [B + 1, L], [X, S] => both (f X (B + 1) L S ·) (g X (B + 1) L S ·)
    | [0, _], [_, _] => some none
    | _, _ => none)
    fun more out L last S =>
      let (lo, hi) := (more.headD 0, more.getLastD 0)
      ([lo + last % 256 % (hi - lo + 1), L], [bitsOfBytesLsb (left 16 out), S], left 16 out)

def ops : List Op := List.map (fun (name, f) => ("second." ++ name, f)) <| List.flatten [
  cshake "cSHAKE128" @cSHAKE128, cshake "cSHAKE256" @cSHAKE256,
  kmac "KMAC128" @KMAC128 @A.KMAC128,
  kmac "KMAC256" @KMAC256 @A.KMAC256,
  kmac "KMACXOF128" @KMACXOF128 @A.KMACXOF128,
  kmac "KMACXOF256" @KMACXOF256 @A.KMACXOF256,
  tuple "TupleHash128" @TupleHash128 @A.TupleHash128,
  tuple "TupleHash256" @TupleHash256 @A.TupleHash256,
  tuple "TupleHashXOF128" @TupleHashXOF128 @A.TupleHashXOF128,
  tuple "TupleHashXOF256" @TupleHashXOF256 @A.TupleHashXOF256,
  parallel "ParallelHash128" @ParallelHash128 @A.ParallelHash128,
  parallel "ParallelHash256" @ParallelHash256 @A.ParallelHash256,
  parallel "ParallelHashXOF128" @ParallelHashXOF128 @A.ParallelHashXOF128,
  parallel "ParallelHashXOF256" @ParallelHashXOF256 @A.ParallelHashXOF256,
  [plain "enc8" fun | [i], [] => given fun h => enc8 ⟨i, h⟩ | _, _ => none,
   plain "right_encode" fun | [x], [] => given (right_encode x ·) | _, _ => none,
   plain "left_encode" fun | [x], [] => given (left_encode x ·) | _, _ => none,
   plain "encode_string" fun | [], [S] => given (encode_string S ·) | _, _ => none,
   plain "bytepad" fun | [w + 1], [X] => given (bytepad X (w + 1) ·) | [0], [_] => some none | _, _ => none,
   plain "substring" fun | [a, b], [X] => some (substring X a b) | _, _ => none,
   ("chars", fun
     | [.bytes x] => let s := x.map (Char.ofNat ·.toNat); some [if h : _ then .bits (chars s h) else .fail]
     | _ => none),
   ("names", fun | [] => some [.bits Name.KMAC, .bits Name.TupleHash, .bits Name.ParallelHash] | _ => none),
   ("bits_to_integer", fun | [.bits b] => some [.int (bits_to_integer b)] | _ => none),
   ("k", fun | [.int (.ofNat R)] => some [.int (intoRange.k R)] | _ => none),
   -- Appendix B with SHAKE128.
   ("intoRange", fun
     | [.int (.ofNat (R + 1)), .int (.ofNat L), .bytes x] =>
       some [if h : _ then .int (intoRange (Fips202.SHAKE128 (bitsOfBytesLsb x)) (R + 1) L h).val else .fail]
     | _ => none)]]

end Run.Sp800185Second
