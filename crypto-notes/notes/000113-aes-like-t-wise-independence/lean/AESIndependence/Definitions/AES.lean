import Shared.Probability.Definitions

/-!
# AES with independent round keys

This is the cipher of FIPS 197, with the round keys and the number of rounds as arguments. `AES/TestVector.lean` checks
it against the worked example of the standard.
-/

namespace AESIndependence.AES

abbrev Byte := BitVec 8

/-- Multiplication by X, modulo X⁸ + X⁴ + X³ + X + 1. -/
def xtime (x : Byte) : Byte := x <<< 1 ^^^ if x.msb then 0x1b else 0

/-- The product in the field of bytes, by Horner's rule on the bits of `y`. -/
def mul (x y : Byte) : Byte := (List.range 8).foldl (fun z i => xtime z ^^^ if y.getMsbD i then x else 0) 0

/-- The 254th power. It inverts every byte but zero. -/
def inv (x : Byte) : Byte := (mul x)^[254] 1

/-- The linear part of the affine map in the S-box. -/
def linear (x : Byte) : Byte := x ^^^ x.rotateLeft 1 ^^^ x.rotateLeft 2 ^^^ x.rotateLeft 3 ^^^ x.rotateLeft 4

def sbox (x : Byte) : Byte := linear (inv x) ^^^ 0x63

/-- A state or a round key. `x c i` is the byte in column `c` and row `i`, and indices are added modulo 4. -/
abbrev State := Fin 4 → Fin 4 → Byte

def subBytes (x : State) : State := fun c i => sbox (x c i)

def shiftRows (x : State) : State := fun c i => x (c + i) i

def mixColumns (x : State) : State := fun c i => mul 2 (x c i) ^^^ mul 3 (x c (i + 1)) ^^^ x c (i + 2) ^^^ x c (i + 3)

def addRoundKey (key x : State) : State := fun c i => x c i ^^^ key c i

/-- One round. The last round has no MixColumns. -/
def round (isLast : Bool) (key x : State) : State :=
  addRoundKey key (if isLast then shiftRows (subBytes x) else mixColumns (shiftRows (subBytes x)))

/-- AES with `r` rounds and the round keys `keys 0, …, keys r`. -/
def encrypt (r : ℕ) (keys : Fin (r + 1) → State) (x : State) : State :=
  Fin.foldl r (fun x j => round (j.val + 1 = r) (keys j.succ) x) (addRoundKey (keys 0) x)

/-- AES with `r` rounds and independent uniform round keys. -/
noncomputable def rounds (r : ℕ) : Law (State → State) := law (encrypt r)

end AESIndependence.AES
