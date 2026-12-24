import ThreeXors.Background.Arithmetic.SubexponentialSize

/-! The property `HintsHard γ` says that, for all large `n`, the hint problem for circuits with `n ^ 3` gates is not
solved at the security level `2 ^ (log n) ^ γ`. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Filter Notions

/-- Hardness at size `2 ^ (log n) ^ γ` of the hint problem for circuits with `n ^ 3` gates. -/
def HintsHard (γ : ℝ) : Prop := ∀ᶠ n : ℕ in atTop, ¬HintSolved n (n ^ 3) (level γ n.log2)

end Pke.IndependentFactors
