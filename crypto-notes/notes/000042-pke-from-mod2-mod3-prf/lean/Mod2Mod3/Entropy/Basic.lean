import Mod2Mod3.Definitions
import Shared.Probability.Entropy.Binary
import Shared.Probability.Entropy.Mixtures

/-! # Our bit, as the key holder sees it

The key holder knows a pattern U, which has one bit for each corner of a cube. Our bit is the entry of U at a uniform
corner, and she does not know the corner. -/

noncomputable section
namespace Mod2Mod3
open Complexity Finset

variable {Corner : Type} [Fintype Corner]

/-- The entropy of our bit given the pattern, if the pattern has the distribution P. -/
def uncertainty (P : Law (Corner → F2)) : ℝ :=
  P.ex fun U => binaryEntropy (#{u | U u = 1} / Fintype.card Corner)

variable [Nonempty Corner]

/-- To someone who knows which corners have a property, whether ours has it is a coin with the corresponding bias. -/
theorem condEntropy_at_corner {Ω : Type} (μ : Law Ω) (E : Ω → Corner → Prop) [DecidableRel E] :
    (μ.prod (unif Corner)).condEntropy (fun (ω, ours) => E ω ours) Prod.fst =
      μ.ex fun ω => binaryEntropy (#{u | E ω u} / Fintype.card Corner) := by
  rw [Law.condEntropy_congr _ _ _ (fun w => decide (E w.1 w.2)) Prod.fst, Law.condEntropy_prod_fst]
  simp only [Law.entropy_indicator, pr_unif]

/-- So `uncertainty` is the conditional Shannon entropy H(X | U) of the paper. -/
theorem uncertainty_eq_condEntropy (P : Law (Corner → F2)) :
    uncertainty P = (P.prod (unif Corner)).condEntropy (fun (U, ours) => U ours) Prod.fst := by
  have same : ∀ x y : F2, (x = 1 ↔ y = 1) ↔ x = y := by decide
  rw [uncertainty, ← condEntropy_at_corner P fun U u => U u = 1]
  exact Law.condEntropy_congr _ _ _ _ _ (by simp) (by simp [same])

end Mod2Mod3
