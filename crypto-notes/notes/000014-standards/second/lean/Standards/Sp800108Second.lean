import Standards.Fips198
import Standards.Sp80038b
import Standards.Sp800185.Fast

/-!
# SP 800-108r1, Key Derivation Using Pseudorandom Functions (August 2022, updated February 2024), second text

The loops of section 4 are read as equations. The blocks `K(1), K(2), …` are a sequence, the input of each call is
a template with two slots filled, and each bit of `K_OUT` is named by its place in the sequence.
-/
namespace Standards.Sp800108Second
open Fips198 Sp80038b Sp800185
set_option exponentiation.threshold 2040

variable {h : Nat}

/-! ## 3 Pseudorandom function -/

/-- 3: `PRF(s, x)`, with outputs of `h` bits. It has no value where the MAC does not take `s` or `x`. -/
abbrev PRF (h : Nat) := Bits → Bits → Option (Vector Bool h)

/-- 3: HMAC, for a hash function that reads a byte from its most significant bit. -/
def PRF.hmac {B L : Nat} (H : HashFunction B L) : PRF (8 * L) := fun s x =>
  if d : _ ∧ _ then some (HMAC bitsMsb (@H) s x d.1 d.2) else none

/-- 3: CMAC, for a block cipher with keys of `w` bits. -/
def PRF.cmac {w b : Nat} [BlockSize b] (CIPH : Vector Bool w → Vector Bool b → Vector Bool b) : PRF b := fun s x =>
  if d : s.length = w then some (CMAC (CIPH (first w s)) x b) else none

/-- 3: the place that place `j` of a string of `n` bits takes when each byte is read from its other end. A last
byte of fewer than eight bits is turned likewise. -/
def opposite {n : Nat} (j : Fin n) : Fin n :=
  ⟨8 * (j / 8) + (min 8 (n - 8 * (j / 8)) - 1 - j % 8), by have := j.isLt; omega⟩

/-- 3: a string in the order of FIPS 202 and SP 800-185, which read a byte from its least significant bit, and back. -/
def turn {n : Nat} (X : Vector Bool n) : Vector Bool n := .ofFn fun j => X[opposite j]

def turn' (X : Bits) : Bits := turn (first X.length X)

/-- 3: a function of FIPS 202 on the strings of this document. -/
def turned {d : Nat} (H : Bits → Vector Bool d) (X : Bits) : Vector Bool d := turn (H (turn' X))

/-! ## 4 Key-derivation function -/

/-- 4: why a function gives the error indicator. -/
inductive Error
  | iterations | outputLength | encoding | domain
  deriving DecidableEq

def orDomain {α : Type} (x : Option α) : Except Error α := x.elim (throw .domain) pure

/-- 4, items 6 and 10: an encoding of integers by strings of one length, which for the counter is `r`. -/
structure Binary where
  length : Nat
  weight : Fin length → Fin length
  onto : ∀ k, ∃ j, weight j = k

structure Counter extends Binary where
  range : 1 ≤ length ∧ length ≤ 32

/-- C: `[T]_2`. Place `j` holds the digit of `2 ^ weight j`. -/
def Binary.digits (e : Binary) (T : Nat) : Vector Bool e.length := .ofFn fun j => T.testBit (e.weight j)

/-- C: the order with the most significant bit first. -/
def Binary.bigEndian (length : Nat) : Binary := ⟨length, Fin.rev, fun k => ⟨k.rev, k.rev_rev⟩⟩

/-- 4, item 11: `{|| [i]_2}`. -/
def optional (r : Option Counter) (i : Nat) : Bits := r.elim [] fun r => r.digits i

/-- 4: the data fields. `chain` is `K(i - 1)` or `A(i)`, and is empty in counter mode. -/
inductive Field
  | chain | counter | label | separator | context | length
  deriving DecidableEq

/-- 4: the order of the fields, from which fixed fields may be left out, and the encoding of `L`. -/
structure Format where
  L₂ : Binary
  order : List Field := [.chain, .counter, .label, .separator, .context, .length]
  valid : order.Nodup ∧ .chain ∈ order ∧ .counter ∈ order := by decide

/-- 4: the input data, with slots for what depends on the iteration. -/
inductive Piece
  | chain | counter | fixed (X : Bits)

abbrev Template := List Piece

def Format.template (f : Format) (Label Context : Bits) (L : Nat) : Except Error Template :=
  f.order.mapM fun
    | .chain => pure .chain
    | .counter => pure .counter
    | .label => pure (.fixed Label)
    | .separator => pure (.fixed (zeros 8))
    | .context => pure (.fixed Context)
    | .length => if L < 2 ^ f.L₂.length then pure (.fixed (f.L₂.digits L)) else throw .encoding

def Template.fill (t : Template) (chain counter : Bits) : Bits :=
  t.flatMap fun | .chain => chain | .counter => counter | .fixed X => X

/-- 4: the fixed input data. -/
def Template.fixed (t : Template) : Bits := t.fill [] []

/-- 4: blocks `X(1), X(2), …`, each of which may have no value. -/
abbrev Sequence (h : Nat) := (i : Nat) → 0 < i → Option (Vector Bool h)

/-- 4: the sequence with `X(i) = G i X(i - 1)`. -/
def orbit (G : Nat → Bits → Option (Vector Bool h)) (X₀ : Bits) : Sequence h
  | 1, _ => G 1 X₀
  | i + 2, _ => (orbit G X₀ (i + 1) (by omega)).bind fun X => G (i + 2) X

variable [NeZero h]

/-- 4: the leftmost `L` bits of `K(1) || … || K(n)`. Bit `j` is bit `j mod h` of `K(⌊j / h⌋ + 1)`. -/
def leftmost (L : Nat) (K : Sequence h) : Option (Vector Bool L) :=
  (Vector.ofFnM fun i : Fin (ceilDiv L h) => K (i + 1) (by omega)).map fun K =>
    .ofFn fun j => (K[j.val / h]'(by
      have := le_ceilDiv_mul L h
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)))[j.val % h]'(Nat.mod_lt _ (Nat.pos_of_neZero h))

/-- 4: what the three modes share, given the bound on `n = ⌈L / h⌉`. -/
def derive (L most : Nat) (K : Sequence h) : Except Error (Vector Bool L) :=
  if ceilDiv L h > most then throw .iterations else orDomain (leftmost L K)

section
variable (F : Bits → Option (Vector Bool h)) (t : Template)

/-- 4.1. `F` is `PRF(K_IN, ·)`. -/
def counterMode (r : Counter) (L : Nat) : Except Error (Vector Bool L) :=
  -- 1., 2., 3., 4b., 5.
  derive L (2 ^ r.length - 1) fun i _ =>
    -- 4a.
    F (t.fill [] (r.digits i))

/-- 4.1: the guard against key control. -/
def counterMode.guarded (r : Counter) (L : Nat) : Except Error (Vector Bool L) := do
  let K₀ ← orDomain (F t.fixed)
  counterMode F (t ++ [.fixed K₀]) r L

/-- 4.2. -/
def feedbackMode (r : Option Counter) (IV : Bits) (L : Nat) : Except Error (Vector Bool L) :=
  -- 1., 2., 4b., 5.
  derive L (2 ^ 32 - 1) <|
    -- 3., 4a.
    orbit (fun i K => F (t.fill K (optional r i))) IV

/-- 4.2: the guard against key control. -/
def feedbackMode.guarded (r : Counter) (L : Nat) : Except Error (Vector Bool L) := do
  let IV ← orDomain (F t.fixed)
  feedbackMode F t (some r) IV L

/-- 4.3. -/
def doublePipelineMode (r : Option Counter) (L : Nat) : Except Error (Vector Bool L) :=
  -- 4., 5a.
  let A := orbit (fun _ => F) t.fixed
  -- 1., 2., 3., 5c., 6.
  derive L (2 ^ 32 - 1) fun i pos =>
    -- 5b.
    (A i pos).bind fun A => F (t.fill A (optional r i))

/-- 4.3: the guard against key control. -/
def doublePipelineMode.guarded (r : Counter) (L : Nat) : Except Error (Vector Bool L) :=
  doublePipelineMode F t (some r) L

end

/-- 4: the modes of iteration. Feedback mode alone takes an `IV`. -/
inductive Mode
  | counter (r : Counter) | feedback (r : Option Counter) | doublePipeline (r : Option Counter)

abbrev Mode.IV : Mode → Type
  | feedback _ => Bits
  | _ => Unit

/-- 4: a member of the families of 4.1 to 4.3. -/
def KDF (prf : PRF h) (m : Mode) (f : Format) (K_IN Label Context : Bits) (IV : m.IV) (L : Nat) :
    Except Error (Vector Bool L) := do
  let t ← f.template Label Context L
  match m, IV with
  | .counter r, _ => counterMode (prf K_IN) t r L
  | .feedback r, IV => feedbackMode (prf K_IN) t r IV L
  | .doublePipeline r, _ => doublePipelineMode (prf K_IN) t r L

/-- 4.4: `KMAC#(K, X, L, S)` on the strings of this document. -/
inductive Variant
  | KMAC128 | KMAC256

def Variant.KMAC (v : Variant) (K X : Bits) (L : Nat) (S : Bits) : Option (Vector Bool L) :=
  if d : _ then
    some (turn (match v with
      | .KMAC128 => Sp800185.KMAC128 (turn' K) (turn' X) L (turn' S) d
      | .KMAC256 => Sp800185.KMAC256 (turn' K) (turn' X) L (turn' S) d))
  else none

/-- 4.4. -/
def kmacKDF (v : Variant) (K_IN Context : Bits) (L : Nat) (Label : Bits := []) : Except Error (Vector Bool L) :=
  -- 1.
  if L > 2 ^ 1040 - 1 then throw .outputLength
  -- 2.
  else orDomain (v.KMAC K_IN Context L Label)

/-! ## 6 Security considerations -/

/-- 6.3: a segment `[a, b)` of keying material of `L` bits. -/
structure Segment (L : Nat) where
  a : Nat
  b : Nat
  within : a < b ∧ b ≤ L

def Segment.Apart {L : Nat} (s s' : Segment L) : Prop := s.b ≤ s'.a ∨ s'.b ≤ s.a

/-- B: `X[a : b]`. -/
def Segment.of {n : Nat} (s : Segment n) (X : Vector Bool n) : Vector Bool (s.b - s.a) :=
  .ofFn fun j => X[s.a + j.val]'(by have := s.within; omega)

/-- 6.3: the keys in segments of which no two overlap. -/
def keys {L m : Nat} (K_OUT : Vector Bool L) (s : Fin m → Segment L) (_h : ∀ i j, i ≠ j → (s i).Apart (s j))
    (i : Fin m) : Vector Bool ((s i).b - (s i).a) :=
  (s i).of K_OUT

end Standards.Sp800108Second
