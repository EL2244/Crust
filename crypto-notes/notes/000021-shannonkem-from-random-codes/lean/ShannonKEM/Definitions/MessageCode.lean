import ShannonKEM.Definitions.ReedSolomon
import ShannonKEM.Definitions.SecretVectors
/-!
# Slots and the message code

The message selects one slot in each component of the ciphertext. The recipient sees the codeword of
that slot plus the noise bits. The message is *decodable* if both of its polynomials win.
-/
noncomputable section
namespace ShannonKEM.Slots
open ReedSolomon

/-- The constants of the message code. -/
structure MessageCode where
  /-- The level of the first polynomial. -/
  first : Level
  /-- The level of the second polynomial. -/
  second : Level
  /-- The number of inner blocks. -/
  n : ℕ
  /-- The number of components in an inner block. -/
  G : ℕ
  /-- The number of noisy bits in a component, which is ℓ_A. -/
  l : ℕ
  /-- A component has `2 ^ b` slots. -/
  b : ℕ
  /-- The slots are numbered by the field that `modulus b p` defines. -/
  p : ℕ

/-- The product of a symbol by the nonzero multiplier `1 + g mod (2 ^ h - 1)`. -/
def times (L : Level) (g : ℕ) (a : Symbol L.h) : Symbol L.h :=
  mul L.poly (1 + g % (2 ^ L.h - 1)) a

/-- The slot that the pair `(a, e)` selects in component `c` of a block: the value at `c + 1` of the
quadratic polynomial whose coefficients are the three bytes of the pair. -/
def slot {h u : ℕ} (b p : ℕ) (a : Symbol h) (e : Symbol u) (c : ℕ) : Symbol b :=
  evalAt p (c + 1) fun (d : Fin 3) (x : Fin b) =>
    if b * d + x < u then bitAt e (b * d + x) else bitAt a (b * d + x - u)

/-! Below, `W s` is the string hashed from the tag with the index `s`: the mask of slot `s` or, after
the last slot, the values for an inner block. `T s` is the entry of the decoding table for slot `s`,
and `y` holds the received bits. -/

variable (C : MessageCode) (W T : ℕ → ℕ → Bit) (y : ℕ → Bit) {lm : ℕ}
namespace MessageCode

/-- The string for inner block `i`: 32 bits for the tie-breaking values, and 32 for each
multiplier. -/
def blockStream (i : ℕ) : ℕ → Bit := W (2 ^ C.b * (C.n * C.G) + i)

/-- The number, among all slots, of the one that the pair `(a, e)` selects in component `c` of block
`i`, after the multipliers are applied. -/
def slotNumber (i : ℕ) (a : Symbol C.first.h) (e : Symbol C.second.h) (c : ℕ) : ℕ :=
  2 ^ C.b * (i * C.G + c) +
  val (slot C.b C.p (times C.first (toNumber (fun x => C.blockStream W i (32 + x)) 32) a)
    (times C.second (toNumber (fun x => C.blockStream W i (64 + x)) 32) e) c)

/-- The first bytes of the message. -/
def firstPolynomial (μ : Fin lm → Bit) : Fin C.first.k → Symbol C.first.h := C.first.coef 0 μ

/-- The other bytes of the message. -/
def secondPolynomial (μ : Fin lm → Bit) : Fin C.second.k → Symbol C.second.h :=
  C.second.coef (C.first.h * C.first.k) μ

/-- The number of the slot that the message `μ` selects in component `j`. -/
def selectedSlot (μ : Fin lm → Bit) (j : ℕ) : ℕ :=
  C.slotNumber W (j / C.G)
    (evalAt C.first.poly (C.first.point (j / C.G)) (C.firstPolynomial μ))
    (evalAt C.second.poly (C.second.point (j / C.G)) (C.secondPolynomial μ)) (j % C.G)

/-- The Hamming distance between the received bits of block `i` and the codewords of the slots that
the pair `(a, e)` selects. -/
def distance (i : ℕ) (a : Symbol C.first.h) (e : Symbol C.second.h) : ℕ :=
  ∑ c : Fin C.G, hammingDist
    (fun x : Fin C.l => T (C.slotNumber W i a e c) x + W (C.slotNumber W i a e c) x)
    (fun x : Fin C.l => y ((i * C.G + c) * C.l + x))

/-- The first polynomial of `μ` wins, and then its second polynomial wins. A decoder has to return
such a message. -/
def Decodable (μ : Fin lm → Bit) : Prop :=
  C.first.Wins (fun (i : Fin C.n) a =>
    max C.first.lo (min C.first.clip (⨅ e, C.distance W T y i a e)))
    (fun i x => C.blockStream W i (C.second.h + x)) (C.firstPolynomial μ) ∧
  C.second.Wins (fun (i : Fin C.n) e =>
    max C.second.lo
    (min C.second.clip (C.distance W T y i (C.first.codeword (C.firstPolynomial μ) i) e)))
    (fun i x => C.blockStream W i x) (C.secondPolynomial μ)

/-- All the values hashed from the tag, 128 bits for each index. -/
abbrev Masks : Type := Table (Fin (2 ^ C.b * (C.n * C.G) + C.n)) (Fin 128)

/-- These values, looked up by their index. -/
def read (g : C.Masks) : ℕ → ℕ → Bit := fun s x => flat g (s * 128 + x)

end MessageCode
end ShannonKEM.Slots
