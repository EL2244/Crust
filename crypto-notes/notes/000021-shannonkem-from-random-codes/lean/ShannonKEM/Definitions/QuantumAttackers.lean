import ShannonKEM.Definitions.Assumptions
import ShannonKEM.Definitions.ChosenCiphertext
/-!
# Quantum attackers, key search and margins

The hash function is a quantum random oracle, and decapsulation queries are classical.
-/
noncomputable section
namespace ShannonKEM.KEM

/-- A parameter set, with the numbers of the quantum theorems. -/
structure QuantumLevel where
  params : Params
  /-- Key search on AES costs 2^lam classical gates, ... -/
  lam : ℕ
  /-- ... or 2^η gates times depth, ... -/
  η : ℕ
  /-- ... and at least 2^β gates at any depth. This field is 2β. -/
  twoβ : ℕ
  /-- The allowance for each ciphertext that the attacker receives or submits. -/
  d : ℕ
  /-- The decoding problem behind the public key: the paper's SD'_A. -/
  keyProblem : SD
  /-- The decoding problem behind a ciphertext: the paper's SD'_B. -/
  slotProblem : SD

def quantumLevel1 : QuantumLevel :=
  { params := shannonKEM1, lam := 143, η := 157, twoβ := 166, d := 2 ^ 31
    keyProblem := ⟨145408, 63960, 248⟩, slotProblem := ⟨146048, 64044, 249⟩ }

/-- For 2^20 ciphertexts at level 1, the paper takes the slightly shorter codes SD''_A and SD''_B. -/
def quantumLevel1Short : QuantumLevel :=
  { quantumLevel1 with keyProblem := ⟨140032, 63960, 248⟩, slotProblem := ⟨140032, 64044, 249⟩ }

def quantumLevel3 : QuantumLevel :=
  { params := shannonKEM3, lam := 207, η := 221, twoβ := 232, d := 2 ^ 32
    keyProblem := ⟨239424, 108565, 332⟩, slotProblem := ⟨238560, 108677, 333⟩ }

def quantumLevel5 : QuantumLevel :=
  { params := shannonKEM5, lam := 272, η := 285, twoβ := 297, d := 2 ^ 33
    keyProblem := ⟨393920, 182613, 428⟩, slotProblem := ⟨389280, 182739, 429⟩ }

namespace QuantumLevel
variable (L : QuantumLevel)

/-- The attacker may hash in superposition. -/
abbrev queries : QuantumInterface :=
  { L.params.attackerQueries hashGates L.d with hash := .hash, hashLayers := 194 }

/-- A quantum attacker on one public key and `S` ciphertexts. -/
abbrev Attacker (S : ℕ) : Type 1 := QuantumProgram L.queries (L.params.Challenge S) Unit

/-- The probability that key search on AES succeeds with classical cost `T`, `g` gates and depth `D`. -/
def keySearch (T g D : ℕ) : ℝ := T / 2 ^ L.lam + min (g * D / 2 ^ L.η : ℝ) (g ^ 2 / 2 ^ L.twoβ)

variable {L} {S : ℕ}

/-- Her classical cost, with the allowance for the work of the solver. Her decapsulation queries are
already counted at `d` each. -/
def T' (E : L.Attacker S) : ℕ := E.classicalCost + L.d * S + 2 ^ 60

/-- Her depth counts as at least 2^40. -/
def D' (E : L.Attacker S) : ℕ := max E.depth (2 ^ 40)

/-- The probability that key search succeeds with her resources. -/
def γ' (E : L.Attacker S) : ℝ := L.keySearch (T' E) E.gates (D' E)

variable (L)

/-- Both decoding problems are hard at `margin` bits below their baselines, for programs that are at
most 2^12 times as deep as `D`, and no deeper than 2^(β + 2). Their classical cost lies another 14 bits
lower, which is `margin + 16` bits below the classical baseline. The paper has 18 to 23 bits in place of
these 14, and so assumes less. A larger margin is a weaker assumption. -/
def Assumption (margin : ℕ) (D : ℕ) : Prop :=
  ∀ p ∈ [L.keyProblem, L.slotProblem],
    let Ξ := p.quantumBaseline / 2 ^ margin
    p.IsQuantumHard Ξ (Ξ / 2 ^ 14) (min (2 ^ 12 * D) (4 * √(2 ^ L.twoβ)))

end QuantumLevel
end ShannonKEM.KEM
