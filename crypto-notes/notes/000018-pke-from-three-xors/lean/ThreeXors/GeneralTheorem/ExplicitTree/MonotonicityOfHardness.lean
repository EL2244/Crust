import ThreeXors.IndependentFactors.ShallowCircuit.LabelAndFunctionCircuits
import ThreeXors.ThreeObjects.HintProblem.ReductionsBetweenHintProblems

/-! # Weakening the hardness of a circuit pair

The theorems of this paper do not need this lemma. It serves other papers. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Pass

open Filter Notions Pke.Keys Pke.BiasedNoise Unif

namespace Circuits
variable {R : ℕ}

/-- A hard circuit pair stays hard for a smaller size and a larger advantage. -/
theorem Hard.mono {Γ : Circuits R} {q s s' : ℕ} {ε ε' : ℝ} (h : Γ.Hard q s ε) (hs : s' ≤ s) (hε : ε ≤ ε') :
    Γ.Hard q s' ε' := ⟨h.pads.mono le_rfl hs hε, fun solved => h.hints (solved.mono hs hε)⟩

end Circuits

end Pke.IndependentFactors.Pass
