import ThreeXors.Definitions

/-! # Encryption with quasi-polynomial security -/
namespace ThreeXors

/-- There is a polynomial-time scheme that is 2^((log t)^β)-secure for β = a/b and all large t. For β > 1 this is above
every polynomial. -/
def Encryption (a b : Nat) : Prop :=
  ∃ (E : Nat → Scheme) (N : Nat), PolyTime _ _ (fun t => (E t).key) ∧ PolyTime _ _ (fun t => (E t).enc) ∧
    PolyTime _ _ (fun t => (E t).dec) ∧ ∀ t ≥ N, ∀ k, k ^ b ≤ t.log2 ^ a → (E t).CCA (2 ^ k)

end ThreeXors
