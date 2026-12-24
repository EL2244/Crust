import ThreeXors.Paper.Definitions

/-! # The main theorem -/

namespace ThreeXors.Paper
open Complexity Cryptography

/-- **Theorem 10.2, the main theorem.** If Goldreich's function with the predicate x₁ + x₂ + x₃ + x₄x₅ and about
n^(1 + 1/d) outputs is one-way, then there is public-key encryption secure against chosen-ciphertext attacks. If it is
subexponentially hard to invert, then there is also indistinguishability obfuscation. The assumption is of interest
for d ≥ 3. -/
def MainTheorem : Prop := ∀ d, 0 < d → GivesPublicKeys (HardToInvert triSumAnd (outputs d))

/-- **Theorem 1.1** and the sentence after it: the same for any balanced predicate and any exponent above 1. -/
def ForAnyPredicate : Prop :=
  ∀ k (P : Str k → F2) m, IsBalanced P → HasPolynomialStretch m → GivesPublicKeys (HardToInvert P m)

end ThreeXors.Paper
