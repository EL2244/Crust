import ThreeXors.Paper.StatementsInFull
import Shared.Quantum.Definitions.PublicKey

/-! # The theorems against quantum attackers

The attackers have classical advice in both the assumption and the conclusion, or quantum advice in both. The schemes
and the decryption queries are classical. An inverter may succeed with any constant probability η < 1/2, where the
paper's statements have 1/4. -/

noncomputable section
namespace ThreeXors.Paper
open Complexity Cryptography Shared.Quantum

/-- G includes NOT, CNOT, Toffoli and Hadamard, and all its gates are unitary. The paper takes a finite set, and another
usual choice is all gates on at most three qubits. Every gate costs one step, so a G with too many large gates makes
the assumptions false. -/
def IsAdmissible (G : Set QGate) : Prop := toffoliHadamard ⊆ G ∧ ∀ g ∈ G, IsUnitary g.matrix

/-- Quantum circuits over the gates G. A size counts gates, queries and ancillas together. -/
def quantumCircuits (G : Set QGate) (advice : Advice) : Attackers where
  OneWay := QOneWayFamily G advice
  Indist μ ν S ε := QIndist G advice S ε μ ν
  CCA := PostQuantumCCA G advice
  Computes := HasQCirc G advice

/-- `AlmostPerfectObfuscationExists`, against V. -/
def Attackers.AlmostPerfectObfuscationExists (V : Attackers) (L : Level) : Prop :=
  ∃ (r p : ℕ → ℕ) (obf : ∀ n, Gates (Fin n) (Fin n) n × Str (r n) → Str (p n)) (eval : ∀ n, Str (p n) × Str n → Str n),
    PolyTime r ∧ Efficient obf ∧ Efficient eval ∧ L fun n S ε =>
      ((unif (Str (r n))).pr fun ρ => ∃ C x, eval n (obf n (C, ρ), x) ≠ C.run x) ≤ ε ∧
      ∀ C C' : Gates _ _ n, C.run = C'.run → V.Indist (law fun ρ => obf n (C, ρ)) (law fun ρ => obf n (C', ρ)) S ε

/-- `GivesPublicKeys`, against V. -/
def Attackers.GivesPublicKeys (V : Attackers) (assumption : Level → Prop) : Prop :=
  (assumption Polynomially → V.CCAEncryptionExists Polynomially) ∧
  (assumption Subexponentially → V.CCAEncryptionExists Exponentially ∧ V.AlmostPerfectObfuscationExists Exponentially)

/-- **If the function is hard for quantum circuits, then the conclusions of the main theorem hold against them.** This
is the second sentence after Theorem 1.1. -/
def QuantumTheorem : Prop := ∀ G advice, IsAdmissible G → ∀ η : ℝ, η < 1 / 2 →
  ∀ k (P : Str k → F2) m, IsBalanced P → HasPolynomialStretch m →
    (quantumCircuits G advice).GivesPublicKeys ((quantumCircuits G advice).HardToInvert P m η)

/-- **Corollary 30.4 and Proposition 30.12.** Theorems 11.1 to 11.3 hold against quantum circuits. -/
def QuantumTheoremsInFull : Prop :=
  ∀ G advice, IsAdmissible G → ∀ η : ℝ, η < 1 / 2 → TheoremsAgainst (quantumCircuits G advice) η

end ThreeXors.Paper
