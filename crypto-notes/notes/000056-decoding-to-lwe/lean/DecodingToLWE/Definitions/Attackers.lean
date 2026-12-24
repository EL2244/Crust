import DecodingToLWE.Definitions.QuantumAttackers
import Shared.Cryptography.Definitions.NoisyEquations

/-! # Classical and quantum attackers

The paper proves its theorem for Boolean circuits and then again for quantum circuits. Here each statement is made once, for
a kind of attackers `𝒜`. For `𝒜 = .classical` the first four notions below are those of the shared library. Each of them
says that attackers of size `S` have advantage, or success probability, at most `δ`. -/

namespace DecodingToLWE
open Complexity Cryptography Shared.Quantum

/-- Boolean circuits, or quantum circuits over a fixed set `G` of gates, with classical or quantum advice. -/
inductive Attackers
  | classical
  | quantum (G : Set QGate) (universal : Quantum.IsUniversalGateSet G) (advice : Advice)

namespace Attackers
variable (𝒜 : Attackers)

/-- They cannot tell `μ` from `ν`. -/
def Indist {X : Type} [Bits X] (μ ν : Law X) (S : ℕ) (δ : ℝ) : Prop :=
  match 𝒜 with
  | classical => μ ≈[S, δ] ν
  | quantum G _ advice => QIndist G advice S δ μ ν

/-- For `(x, y)` drawn from `μ`, they cannot find `y` from `x`. -/
def Unpredictable {X Y : Type} [Bits X] [Bits Y] (μ : Law (X × Y)) (S : ℕ) (δ : ℝ) : Prop :=
  match 𝒜 with
  | classical => Cryptography.Unpredictable μ S δ
  | quantum G _ advice => QUnpredictable G advice μ S δ

/-- They cannot tell which of two messages was encrypted, even if they chose both after seeing the public key. -/
def CPA {PK SK C : Type} [Bits PK] [Bits C] {l : ℕ} (E : Encryption PK SK (Str l) C) (S : ℕ) (δ : ℝ) : Prop :=
  match 𝒜 with
  | classical => E.CPA S δ
  | quantum G _ advice => Quantum.CPA G advice E S δ

/-- They cannot tell the noisy equations `(A, A x + e)` from `(A, y)` with `y` uniform. -/
def DecisionHard {R ι κ : Type} [Semiring R] [Finite R] [Bits R] [Finite ι] [Fintype κ] (P : NoisyEquations R ι κ) :
    ℕ → ℝ → Prop :=
  𝒜.Indist P.sample (P.matrix.prod (unif (ι → R)))

/-- A worst-case notion. Some attacker of size `S` accepts every input in `yes` and rejects every input in `no`. A quantum
circuit may be wrong with probability 1/3. -/
def Separates {X : Type} [Bits X] (yes no : Set X) (S : ℕ) : Prop :=
  match 𝒜 with
  | classical => ∃ D : X → F2, HasCirc D S ∧ (∀ x ∈ yes, D x = 1) ∧ ∀ x ∈ no, D x = 0
  | quantum G _ advice => ∃ D : X → Law F2, HasQCirc G advice D S ∧
      (∀ x ∈ yes, 2 / 3 ≤ (D x).pr (· = 1)) ∧ ∀ x ∈ no, (D x).pr (· = 1) ≤ 1 / 3

end Attackers
end DecodingToLWE
