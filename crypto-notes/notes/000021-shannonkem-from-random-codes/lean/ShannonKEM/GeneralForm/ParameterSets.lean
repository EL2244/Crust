import ShannonKEM.GeneralForm.Circuits
import ShannonKEM.Definitions.Parameters
/-!
# The parameter sets

The numbers of the paper's tables, with the constants that these proofs give. The losses are slightly
below the paper's, and the circuit for an encryption at level 5 is slightly larger.
-/
namespace ShannonKEM
open Scheme Slots

/-- A parameter set, and the numbers that the theorems claim for it. -/
structure ParameterSet where
  /-- The message code, which also fixes ℓ_A and ℓ_B. -/
  code : MessageCode
  /-- The dimension of the matrix. -/
  k : ℕ
  /-- The weight of the recipient's vectors. -/
  ta : ℕ
  /-- The weight of the sender's vectors. -/
  tb : ℕ
  /-- The length of the message. -/
  m : ℕ
  /-- The length of the hash chain. -/
  κ : ℕ
  /-- The bounds of the overlap test. -/
  overlap : OverlapBounds
  /-- The length of the code in the assumption, which is `2 k`. -/
  n : ℕ
  /-- Its number of parity checks. -/
  r : ℕ
  /-- The losses, overheads and failure bounds. -/
  constants : Constants
  /-- The assumed cost of decoding for an attack on one key and one ciphertext. -/
  assumedCost : ℕ
  /-- For an attack on many, the assumed cost for each key. -/
  costPerKey : ℕ
  /-- The same for each ciphertext. -/
  costPerCiphertext : ℕ
  /-- Key search on AES costs `2 ^ keySearch` gates. -/
  keySearch : ℕ
  /-- A bound on the failure probability of almost every key. -/
  usualFailure : ℚ
  /-- A bound on the fraction of the keys that exceed it. -/
  unusualKeys : ℚ
  /-- The gates of an encryption, without the message code. -/
  encryptionGates : ℕ
  /-- The hash queries of an encryption. -/
  encryptionQueries : ℕ
  /-- The gates that compute the decoding table and the received bits. -/
  stripGates : ℕ
  /-- The gates of one admissible decoder. -/
  decoderGates : ℕ

namespace ParameterSet
variable (X : ParameterSet)

/-- The dimensions of the scheme. -/
abbrev scheme : Parameters := parametersOf X.code X.k X.ta X.tb X.m X.κ X.overlap

/-- `C` is the specified message code, with a decoder that finds every decodable message. -/
abbrev Admits (C : Coding) : Prop := Admissible X.code X.k X.ta X.tb X.m X.κ X.overlap C

/-- The bound on the mean failure probability of a key. -/
abbrev meanFailure : ℚ := 1 / 2 ^ X.constants.f

/-- The bound on the failure probability of every key that passes the overlap test. -/
abbrev everyKeyFailure : ℚ := 1 / 2 ^ X.constants.f''

end ParameterSet

/-- ShannonKEM-1. -/
def level1 : ParameterSet where
  code := code1
  k := 63744; ta := 248; tb := 248; m := 144; κ := 4096
  overlap := { B1 := 151230, B2 := 154, B3 := 39 }
  n := 127488; r := 64044
  constants :=
    { lgWmax := 240, lgG := 50, s := 31, u := 34,
      ΦA := 3180000, ΦB := 2758000, f := 134, f' := 132, f'' := 128 }
  assumedCost := 2 ^ 167
  costPerKey := 548 * 2 ^ 160; costPerCiphertext := 548 * 2 ^ 156; keySearch := 143
  usualFailure := 127 / 2 ^ 139; unusualKeys := 15 / 2 ^ 47
  encryptionGates := 10 * 2 ^ 30; encryptionQueries := 18 * 2 ^ 16
  stripGates := 2 ^ 38; decoderGates := 2 ^ 44

/-- ShannonKEM-3. -/
def level3 : ParameterSet where
  code := code3
  k := 108288; ta := 332; tb := 332; m := 208; κ := 4096
  overlap := { B1 := 258866, B2 := 211, B3 := 49 }
  n := 216576; r := 108677
  constants :=
    { lgWmax := 304, lgG := 53, s := 32, u := 35,
      ΦA := 7251000, ΦB := 6047000, f := 198, f' := 197, f'' := 192 }
  assumedCost := 2 ^ 232
  costPerKey := 955 * 2 ^ 225; costPerCiphertext := 548 * 2 ^ 221; keySearch := 207
  usualFailure := 15 / 2 ^ 201; unusualKeys := 3 / 2 ^ 43
  encryptionGates := 26 * 2 ^ 30; encryptionQueries := 52 * 2 ^ 16
  stripGates := 2 ^ 40; decoderGates := 2 ^ 45

/-- ShannonKEM-5. -/
def level5 : ParameterSet where
  code := code5
  k := 182272; ta := 428; tb := 428; m := 264; κ := 8192
  overlap := { B1 := 424724, B2 := 252, B3 := 59 }
  n := 364544; r := 182739
  constants :=
    { lgWmax := 370, lgG := 55, s := 34, u := 37,
      ΦA := 11550000, ΦB := 10500000, f := 264, f' := 262, f'' := 256 }
  assumedCost := 2 ^ 298
  costPerKey := 675 * 2 ^ 291; costPerCiphertext := 588 * 2 ^ 287; keySearch := 272
  usualFailure := 15 / 2 ^ 266; unusualKeys := 3 / 2 ^ 44
  encryptionGates := 63 * 2 ^ 30; encryptionQueries := 133 * 2 ^ 16
  stripGates := 2 ^ 41; decoderGates := 2 ^ 50

end ShannonKEM
