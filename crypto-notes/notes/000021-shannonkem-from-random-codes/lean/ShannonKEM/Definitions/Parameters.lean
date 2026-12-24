import ShannonKEM.Definitions.MessageCode
/-!
# The three parameter sets

The numbers of the paper's tables.
-/
namespace ShannonKEM
open Slots

/-- The message code of ShannonKEM-1. -/
def code1 : MessageCode where
  first :=
    { h := 8, k := 2, poly := 27, w := 2, lo := 63, clip := 203, theta := 188,
      eta := 2, most := 5,
      C := [[15, 15, 12], [15]] }
  second :=
    { h := 16, k := 8, poly := 43, w := 16845, lo := 0, clip := 504, theta := 199,
      eta := 2, most := 7,
      C := [[21, 18, 18, 15, 15, 12, 9, 9, 6, 6, 6, 3, 3],
        [18, 15, 15, 11, 11, 8, 7, 4, 4],
        [14, 10, 10, 5, 5],
        [10, 6, 6]] }
  n := 13
  G := 6
  l := 84
  b := 8
  p := 27

/-- The message code of ShannonKEM-3. -/
def code3 : MessageCode where
  first :=
    { h := 8, k := 4, poly := 27, w := 2, lo := 84, clip := 279, theta := 261,
      eta := 2, most := 5,
      C := [[15, 12, 12, 12, 9, 9, 9], [14, 12, 12, 8, 8], [10, 9, 8], [6]] }
  second :=
    { h := 16, k := 11, poly := 43, w := 16845, lo := 0, clip := 672, theta := 274,
      eta := 2, most := 7,
      C := [[21, 18, 18, 15, 15, 15, 12, 12, 12, 9, 9, 6, 6, 6, 6, 3, 3, 3, 3, 3, 3],
        [20, 17, 16, 14, 12, 11, 10, 8, 7, 7, 4, 4, 4],
        [16, 13, 12, 9, 8, 5, 5, 5],
        [12, 9, 6, 6, 6],
        [7]] }
  n := 17
  G := 6
  l := 112
  b := 8
  p := 27

/-- The message code of ShannonKEM-5. -/
def code5 : MessageCode where
  first :=
    { h := 8, k := 7, poly := 27, w := 2, lo := 94, clip := 318, theta := 296,
      eta := 2, most := 5,
      C := [[15, 15, 15, 12, 12, 9, 9, 6, 6, 3, 3, 3, 3],
        [16, 12, 12, 8, 8, 7, 4],
        [12, 10, 9, 5, 5],
        [6]] }
  second :=
    { h := 16, k := 13, poly := 43, w := 16845, lo := 0, clip := 756, theta := 313,
      eta := 2, most := 6,
      C := [[18, 15, 15, 12, 9, 9, 9, 9, 6, 6, 6, 6, 6, 3, 3, 3, 3],
        [15, 12, 11, 8, 7, 7, 4, 4, 4, 4, 4, 4],
        [11, 8, 5, 5, 5, 5],
        [6, 6, 6]] }
  n := 20
  G := 6
  l := 126
  b := 8
  p := 27

namespace KEM

/-- A parameter set of ShannonKEM. -/
structure Params where
  /-- The matrix `A` has `k` rows and `k` columns. -/
  k : ℕ
  /-- A secret vector has length `2 k` and weight `t`. -/
  t : ℕ
  /-- The length of the message. -/
  m : ℕ
  /-- The length of the hash chain. -/
  κ : ℕ
  /-- The length of the shared key. -/
  keyLength : ℕ
  /-- The bounds of the overlap test. -/
  overlap : Scheme.OverlapBounds
  /-- The message code. -/
  code : MessageCode
  /-- A bound on the gates that hash a public key and a ciphertext: the paper's e. -/
  digestGates : ℕ

/-- The number of the recipient's secret vectors. -/
abbrev Params.ℓA (P : Params) : ℕ := P.code.l

/-- The number of the sender's secret vectors, and of the components of a ciphertext. -/
abbrev Params.ℓB (P : Params) : ℕ := P.code.n * P.code.G

/-- The number of slots, in all components together. -/
abbrev Params.slots (P : Params) : ℕ := 2 ^ P.code.b * P.ℓB

/-- ShannonKEM-1. -/
def shannonKEM1 : Params :=
  { k := 63744, t := 248, m := 144, κ := 4096, keyLength := 256, code := code1
    overlap := { B1 := 151230, B2 := 154, B3 := 39 }, digestGates := 2 ^ 31 }

/-- ShannonKEM-3. -/
def shannonKEM3 : Params :=
  { k := 108288, t := 332, m := 208, κ := 4096, keyLength := 256, code := code3
    overlap := { B1 := 258866, B2 := 211, B3 := 49 }, digestGates := 2 ^ 32 }

/-- ShannonKEM-5. -/
def shannonKEM5 : Params :=
  { k := 182272, t := 428, m := 264, κ := 8192, keyLength := 384, code := code5
    overlap := { B1 := 424724, B2 := 252, B3 := 59 }, digestGates := 2 ^ 33 }

end KEM
end ShannonKEM
