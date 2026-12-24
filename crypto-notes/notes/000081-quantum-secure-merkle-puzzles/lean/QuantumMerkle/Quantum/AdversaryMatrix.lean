import QuantumMerkle.Definitions.Protocols
import Shared.Probability.Fourier.Cube
import Shared.Quantum.Compressed.Purified

/-! # Adversary matrices (Definition 5.6)

In a distinguishing problem, `ω` is drawn from a law `μ`, and the task is to guess a bit `c` from the oracle `H ω c`. The
paper's state `|μ⟩`, whose amplitudes are the square roots of the probabilities, is `lawKet μ`. -/

noncomputable section
namespace QuantumMerkle
open Matrix Complexity Cryptography Shared.Quantum
open scoped Kronecker
variable {Ω X : Type} [Fintype Ω] [DecidableEq Ω] {b : ℕ}

/-- `⟨ψ|A|ψ⟩` -/
def meanIn (ψ : Ket Ω) (A : Op Ω) : ℝ := (braket ψ (A *ᵥ ψ)).re

/-- The diagonal matrix with the entries `(-1) ^ f ω`. -/
def signs (f : Ω → F2) : Op Ω := diagonal fun ω => (bitSign (f ω) : ℝ)

/-- The Pauli matrix `X`, which flips a bit. -/
def pauliFlip : Op F2 := Matrix.swap ℂ 0 1

/-- **Definition 5.6.** An `(α, β)`-adversary matrix lies between `0` and `1`, starts near `1`, and nearly commutes with every
query, where a query is written in the Hadamard basis of the answer register. -/
structure IsAdversaryMatrix (μ : Law Ω) (H : Ω → F2 → X → Str b) (α β : ℝ) (Γ : Op Ω) : Prop where
  isEffect : IsEffect Γ
  start : 1 - α ≤ meanIn (lawKet μ) Γ
  query : ∀ x y, ⁅Γ ⊗ₖ pauliFlip, signs fun r : Ω × F2 => y ⬝ᵥ H r.1 r.2 x⁆.opNorm ≤ β

end QuantumMerkle
