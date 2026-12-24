import ShannonKEM.Definitions.QuantumAttackers
import OneInstance.Definitions.Scheme
/-!
# The three parameter sets

ShannonKEM, the decoding problem and the costs of key search on AES are defined in the project `shannonkem-from-random-codes`.
The dimensions of the LWE component, its secret vectors and the LWE problem are defined in `lwe-kem-from-one-instance`.
-/
noncomputable section
namespace EitherKEM
open ShannonKEM.KEM

/-- What is assumed against an attack on a given number of ciphertexts. The three costs are the binary logarithms in
Table 3. -/
structure AssumedCosts where
  ciphertexts : ℕ
  decoding : ℕ
  lwe : ℕ
  quantumLWE : ℕ
  /-- ShannonKEM's quantum assumption is about the two decoding problems of this parameter set, ... -/
  codes : QuantumLevel
  /-- ... and lies this many bits below Grover's search on Prange's algorithm (Section 5). -/
  margin : ℕ

/-- A parameter set of EitherKEM. -/
structure Level where
  /-- ShannonKEM at the same security level, with the costs of key search on AES. -/
  shannon : QuantumLevel
  /-- The length of the code, its number of checks and the number of errors. -/
  decoding : SD
  /-- The dimensions of the LWE component (Table 4) and of the LWE problem. -/
  lwe : OneInstance.Parameters
  /-- A column of the LWE matrix is read from this many blocks of hash output. -/
  blocks : ℕ
  /-- The allowance for each ciphertext that the attacker receives or submits: about one encryption. -/
  d : ℕ
  /-- The bounds on the failure probabilities of the two components. -/
  (δ₁ δ₂ : ℝ)
  assumed : List AssumedCosts

/-- EitherKEM-1. -/
def level1 : Level where
  shannon := quantumLevel1
  decoding := ⟨127488, 64044, 248⟩
  lwe := OneInstance.set₁
  blocks := 47
  d := 2 ^ 39
  δ₁ := 1 / 2 ^ 134
  δ₂ := 1 / 2 ^ (202.3 : ℝ)
  assumed := [
    { ciphertexts := 1, decoding := 168, lwe := 188, quantumLWE := 257
      codes := quantumLevel1, margin := 48 },
    { ciphertexts := 2 ^ 20, decoding := 186, lwe := 206, quantumLWE := 275
      codes := quantumLevel1Short, margin := 17 }]

/-- EitherKEM-3. -/
def level3 : Level where
  shannon := quantumLevel3
  decoding := ⟨216576, 108677, 332⟩
  lwe := OneInstance.set₂
  blocks := 62
  d := 2 ^ 40
  δ₁ := 1 / 2 ^ 198
  δ₂ := 1 / 2 ^ (356.3 : ℝ)
  assumed := [
    { ciphertexts := 1, decoding := 233, lwe := 250, quantumLWE := 351
      codes := quantumLevel3, margin := 65 },
    { ciphertexts := 2 ^ 20, decoding := 251, lwe := 267, quantumLWE := 368
      codes := quantumLevel3, margin := 34 }]

/-- EitherKEM-5. -/
def level5 : Level where
  shannon := quantumLevel5
  decoding := ⟨364544, 182739, 428⟩
  lwe := OneInstance.set₃
  blocks := 77
  d := 2 ^ 41
  δ₁ := 1 / 2 ^ 264
  δ₂ := 1 / 2 ^ (282.5 : ℝ)
  assumed := [
    { ciphertexts := 1, decoding := 299, lwe := 317, quantumLWE := 450
      codes := quantumLevel5, margin := 95 },
    { ciphertexts := 2 ^ 20, decoding := 317, lwe := 334, quantumLWE := 467
      codes := quantumLevel5, margin := 62 }]

def levels : List Level := [level1, level3, level5]

namespace Level
variable (L : Level)

/-- The parameters of ShannonKEM. -/
abbrev code : Params := L.shannon.params

/-- Both components use the same hash function. It maps an input of 1040, 1104 or 1160 bits to one block of 1088. -/
abbrev Hash : Type := L.code.Hash

/-- The length of the shared key and of both component keys. -/
abbrev κ : ℕ := L.code.keyLength

/-- The LWE matrix has `n` rows and `n` columns. -/
abbrev n : ℕ := L.lwe.n

/-- The recipient has `ℓA` secret vectors. The sender has `ℓB = 16`. -/
abbrev ℓA : ℕ := L.lwe.ℓA

end Level
end EitherKEM
