import ShannonKEM.Definitions.Bits
/-!
# SHAKE256 and the tree hash

The security theorems allow any small circuits for the hashes of the public key and the ciphertext.
This file is needed only to say that the specified hashes are such circuits. It follows FIPS 202.
-/
namespace ShannonKEM.Keccak

abbrev State : Type := Vector Bit 1600

/-- Bit `z` of lane `(x, y)`. The coordinates wrap around. -/
def State.bit (A : State) (x y z : ℕ) : Bit := A[64 * (5 * (y % 5) + x % 5) + z % 64]

def State.of (f : ℕ → ℕ → ℕ → Bit) : State :=
  Vector.ofFn fun i => f (i.1 / 64 % 5) (i.1 / 320) (i.1 % 64)

def parity (A : State) (x z : ℕ) : Bit :=
  A.bit x 0 z + A.bit x 1 z + A.bit x 2 z + A.bit x 3 z + A.bit x 4 z

def θ (A : State) : State :=
  .of fun x y z => A.bit x y z + parity A (x + 4) z + parity A (x + 1) (z + 63)

/-- The rotation of lane `(x, y)`. -/
def offset (x y : ℕ) : ℕ :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56,
    14].getD (5 * y + x % 5) 0

def ρπ (A : State) : State := .of fun x y z => A.bit (x + 3 * y) x (z + 64 - offset (x + 3 * y) x)

def χι (roundConstant : ℕ) (A : State) : State := .of fun x y z =>
  A.bit x y z + (A.bit (x + 1) y z + 1) * A.bit (x + 2) y z +
    if x = 0 ∧ y = 0 ∧ roundConstant.testBit z then 1 else 0

def roundConstants : List ℕ :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- Keccak-f[1600]. -/
def permute (A : State) : State := roundConstants.foldl (fun A c => χι c (ρπ (θ A))) A

/-- The state after the first blocks of a padded string. -/
def absorb (s : ℕ → Bit) : ℕ → State
  | 0 => .of fun _ _ _ => 0
  | j + 1 =>
    let A := absorb s j
    permute <| .of fun x y z =>
      A.bit x y z + if 5 * y + x < 17 then s (1088 * j + 64 * (5 * y + x) + z) else 0

/-- The first `n` bits of `x`, followed by `y`. -/
def concat (n : ℕ) (x y : ℕ → Bit) : ℕ → Bit := fun p => if p < n then x p else y (p - n)

/-- The state of SHAKE256 after the first `n` bits of `s`. Its first 1088 bits are output. -/
def shake256 (n : ℕ) (s : ℕ → Bit) : State :=
  let blocks := (n + 5) / 1088 + 1
  absorb (concat n s fun p => if p < 5 ∨ n + p + 1 = 1088 * blocks then 1 else 0) blocks

def State.output (A : State) (p : ℕ) : Bit := A.bit (p / 64) (p / 320) p

/-- **Tree**, for a domain and the identifier of the parameter set. Eight leaves hash every eighth
word of the string `s` of length `n`, which is followed by zeros. The root hashes the string `p` of
length `m`, and the leaves. -/
def tree (domain id m : ℕ) (p : ℕ → Bit) (n : ℕ) (s : ℕ → Bit) : ℕ → Bit :=
  let header (node : ℕ) := concat 64 fun i =>
    if (domain + 2 ^ 8 * id + 2 ^ 16 * node).testBit i then 1 else 0
  let leaf (l : ℕ) := shake256 (64 + 64 * ((n + 511) / 512)) <|
    header (l + 1) fun i => s (512 * (i / 64) + 64 * l + i % 64)
  State.output <| shake256 (64 + m + 8 * 512) <|
    header 0 <| concat m p fun i => (leaf (i / 512 % 8)).output (i % 512)

end ShannonKEM.Keccak
