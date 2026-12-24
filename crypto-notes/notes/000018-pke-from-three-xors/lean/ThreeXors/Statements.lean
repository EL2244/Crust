import ThreeXors.Definitions

/-! # The main theorem, in the working definitions

This is the form in which the proof reaches the main theorem. The form for the reader is in `Paper/Statements`. The folder
`Statements` has the other results in the working definitions. -/
namespace ThreeXors

/-- **Main theorem.** If Goldreich's function with the predicate x₁ + x₂ + x₃ + x₄x₅ and about n^(1 + 1/d) outputs is
one-way, then there is public-key encryption secure against chosen-ciphertext attacks. If it is subexponentially hard
to invert, then there is also indistinguishability obfuscation. The assumption is of interest for d ≥ 3. -/
def MainTheorem : Prop := ∀ d, 0 < d → GivesPublicKeys (GoldreichOneWay triSumAnd d)

/-- The same for every balanced predicate. -/
def MainTheoremForBalanced : Prop :=
  ∀ k d (P : Bits (Fin k) → Fin 2), 0 < d → IsBalanced P → GivesPublicKeys (GoldreichOneWay P d)

end ThreeXors
