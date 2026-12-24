import ShannonKEM.Definitions.QuantumAttackers
/-!
# Security against quantum attackers

The paper's Theorem 6.1, with the margins of its table. `γ' E` is the probability that key search on AES
succeeds with the resources of the attacker `E`. Like all programs here, she follows a fixed schedule.
The assumed classical cost is somewhat higher than the paper's (see `QuantumLevel.Assumption`).
-/
noncomputable section
namespace ShannonKEM.KEM

namespace QuantumLevel
variable (L : QuantumLevel)

/-- **General attackers** on up to `most` ciphertexts: a complete break costs as much as key search.
The main case is `j = 0`. The others say what is left if decoding is `j` bits easier than assumed. -/
def ResistsGeneralAttackers (most margin : ℕ) : Prop :=
  ∀ (X : L.params.Implementation) (S : ℕ), S ≤ most → ∀ (E : L.Attacker S) (j : ℕ),
    L.Assumption (margin + j) (D' E) → 2 ^ j * γ' E ≤ 1 →
    X.advantage E.accepts ≤ min (1 / 2) √(2 ^ j * γ' E)

/-- **One-circuit attackers** do no better than key search, at any cost. -/
def ResistsOneCircuitAttackers (most margin : ℕ) : Prop :=
  ∀ (X : L.params.Implementation) (S : ℕ), S ≤ most → ∀ (E : L.Attacker S) (j : ℕ),
    L.Assumption (margin + j) (D' E) → E.IsOneCircuit →
    X.advantage E.accepts ≤ 2 ^ j * γ' E

/-- **The next parameter set compensates for the square root**: general attackers do no better than
key search at the `lower` level, up to an additive 2^(j - 66) if decoding is `j` bits easier than
assumed. -/
def MatchesLowerLevel (lower : QuantumLevel) (most margin : ℕ) : Prop :=
  ∀ (X : L.params.Implementation) (S : ℕ), S ≤ most → ∀ (E : L.Attacker S) (j : ℕ), j ≤ 64 →
    L.Assumption (margin + j) (D' E) →
    X.advantage E.accepts ≤ lower.keySearch (T' E) E.gates (D' E) + 2 ^ j / 2 ^ 66

end QuantumLevel

/-- The quantum baseline has this many bits, rounded down. -/
def SD.HasQuantumBaseline (p : SD) (bits : ℕ) : Prop :=
  2 ^ bits ≤ p.quantumBaseline ∧ p.quantumBaseline ≤ 2 * 2 ^ bits

/-- The baselines from which the margins are measured. -/
def QuantumBaselines : Prop :=
  quantumLevel1.keyProblem.HasQuantumBaseline 291 ∧ quantumLevel1.slotProblem.HasQuantumBaseline 293 ∧
  quantumLevel1Short.keyProblem.HasQuantumBaseline 278 ∧
  quantumLevel1Short.slotProblem.HasQuantumBaseline 278 ∧
  quantumLevel3.keyProblem.HasQuantumBaseline 376 ∧ quantumLevel3.slotProblem.HasQuantumBaseline 375 ∧
  quantumLevel5.keyProblem.HasQuantumBaseline 472 ∧ quantumLevel5.slotProblem.HasQuantumBaseline 465

/-- **Theorem 6.1(a)**, for one ciphertext and for 2^20. -/
def GeneralQuantumAttackers : Prop :=
  quantumLevel1.ResistsGeneralAttackers 1 48 ∧ quantumLevel1Short.ResistsGeneralAttackers (2 ^ 20) 17 ∧
  quantumLevel3.ResistsGeneralAttackers 1 65 ∧ quantumLevel3.ResistsGeneralAttackers (2 ^ 20) 34 ∧
  quantumLevel5.ResistsGeneralAttackers 1 95 ∧ quantumLevel5.ResistsGeneralAttackers (2 ^ 20) 62

/-- **Theorem 6.1(b)**, for one ciphertext and for 2^20. -/
def OneCircuitAttackers : Prop :=
  quantumLevel1.ResistsOneCircuitAttackers 1 40 ∧ quantumLevel1Short.ResistsOneCircuitAttackers (2 ^ 20) 27 ∧
  quantumLevel3.ResistsOneCircuitAttackers 1 55 ∧ quantumLevel3.ResistsOneCircuitAttackers (2 ^ 20) 44 ∧
  quantumLevel5.ResistsOneCircuitAttackers 1 84 ∧ quantumLevel5.ResistsOneCircuitAttackers (2 ^ 20) 73

/-- ShannonKEM-3 matches key search on AES-128, and ShannonKEM-5 on AES-192, up to that term. -/
def OneLevelLower : Prop :=
  quantumLevel3.MatchesLowerLevel quantumLevel1 1 65 ∧
  quantumLevel3.MatchesLowerLevel quantumLevel1 (2 ^ 20) 34 ∧
  quantumLevel5.MatchesLowerLevel quantumLevel3 1 95 ∧
  quantumLevel5.MatchesLowerLevel quantumLevel3 (2 ^ 20) 62

end ShannonKEM.KEM
