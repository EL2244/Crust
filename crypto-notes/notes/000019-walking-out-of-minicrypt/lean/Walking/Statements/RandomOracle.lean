import Walking.Definitions.RandomOracle
/-! # Statement: key agreement from a random oracle

Alice and Bob ask at most `QA` and `QB` queries, and `γ` is Eve's loss. The proof is in
`Walking.Minicrypt.RandomOracle`. -/
namespace Walking.Statements
open QueryModel

/-- Relative to a random oracle, every protocol is broken with loss `γ` by at most `42 QA QB / γ` queries.
The same number is also at most `17 QA QB / γ²`, which gives the theorem of Barak and Mahmoody. -/
def RandomOracleUpperBound : Prop :=
  ∀ (Q A M K RA RB : Type) [Enum Q] [Enum A] [Enum RA] [Enum RB] [Enum (Q → A)]
    (D : Randomness Q A RA RB) (P : Protocol Q A M K RA RB) (QA QB : Nat) (γ : Rat),
    0 < QA → 0 < QB → 0 < γ → γ ≤ 1 →
    (∀ a b H, P.costA a b H ≤ QA) → (∀ a b H, P.costB a b H ≤ QB) →
    ∃ N : Nat, N * γ ≤ 42 * QA * QB ∧ N * (γ * γ) ≤ 17 * QA * QB ∧ Broken D P N γ

end Walking.Statements
