import EitherKEM.Definitions.Parameters
import ShannonKEM.Statements.Quantum
/-!
# What is quoted about the security of ShannonKEM
-/
noncomputable section
namespace EitherKEM.Companions
open ShannonKEM.KEM

/-- ShannonKEM's classical theorem, at the costs of Table 3. They are about a bit above those that ShannonKEM assumes,
so the advantage is less than half of that of key search. -/
def ClassicalBound : Prop :=
  ∀ L ∈ levels, ∀ W ∈ L.assumed, L.decoding.IsHard (2 ^ W.decoding) → ∀ X : L.code.Implementation, ∀ J ≤ W.ciphertexts,
    ∀ B : ClassicalProgram (L.code.attackerQueries (2 ^ 14) (L.d / 8)) (L.code.Challenge J) Unit,
      X.advantage B.accepts ≤ 0.45 * ((B.cost + 2 ^ 58 : ℕ) / 2 ^ L.shannon.lam)

/-- ShannonKEM's quantum theorem, in its main case. -/
def QuantumBound : Prop :=
  ∀ L ∈ levels, ∀ W ∈ L.assumed, ∀ X : L.code.Implementation, ∀ J ≤ W.ciphertexts, ∀ B : L.shannon.Attacker J,
    W.codes.Assumption W.margin (QuantumLevel.D' B) → QuantumLevel.γ' B ≤ 1 →
    X.advantage B.accepts ≤ √(QuantumLevel.γ' B)

end EitherKEM.Companions
