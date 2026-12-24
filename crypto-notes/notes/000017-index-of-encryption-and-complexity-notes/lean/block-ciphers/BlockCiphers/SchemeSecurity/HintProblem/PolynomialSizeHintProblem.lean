import ThreeXors.Background.Library
import ThreeXors.Background.Arithmetic.SubexponentialSize
import ThreeXors.ThreeObjects.HintProblem.GeneralizedHintProblem

/-! The property `HardAt γ` says that for all large `m` the hint problem is hard for some map of polynomial size
with labels of `m` bits. Hardness is against circuits of size about `2 ^ (log m) ^ γ`, with the inverse of this size
as the advantage. -/

open scoped Classical

noncomputable section
namespace Pke.WeakPrfs
open Filter Notions Pke.Keys Pke.IndependentFactors

def HardAt (γ : ℝ) : Prop := ∃ c : ℕ, ∀ᶠ m : ℕ in atTop, ∃ (r v : ℕ) (f : V r × V v → Fin v → V m) (i₀ : Fin v),
  2 ≤ v ∧ r ≤ m ^ c ∧ v ≤ m ^ c ∧ HasCirc f (m ^ c) ∧ ¬Solved f i₀ (level γ m.log2) (1 / level γ m.log2)

end Pke.WeakPrfs
