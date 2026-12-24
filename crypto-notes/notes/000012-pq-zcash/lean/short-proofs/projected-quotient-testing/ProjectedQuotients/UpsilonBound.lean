import ProjectedQuotients.LowCandidatePairs
import ProjectedQuotients.PlaneMeetConvexity
/-! `staggered_test`: `E Ξ ≤ 𝖯` and what `Ξ < 1` gives. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr)
variable {B W ι : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι]
  {d n As r : ℕ} {x : ι → B} {U : ι → W → B}

theorem ups (hn : Fintype.card ι ≤ n) {low : Finset (ℕ × ℕ)} {cls : Finset Cls} (hs : Sorted d As r low cls)
    (e : ℕ) {ε' : ℝ} (h1 : 0 < ε') :
    Pr (fun z : W → degreeLT B e => ¬ ∀ L ⊆ cands d x U As r, (∀ φ ∈ L, (nrm d φ, miss x U As φ) ∈ low) →
      (∀ φ ∈ L, ∀ φ' ∈ L, φ ≠ φ' → ∃ lam Pl, SampledLists.IsPl d lam Pl ∧ φ ∈ Pl ∧ φ' ∈ Pl ∧ nrm d φ ≤ lam ∧
        nrm d φ' ≤ lam ∧ Meets d Pl z) →
      ∃ φs : Option (Vec B W), (∀ φ ∈ φs, φ ∈ L) ∧
        ∑ φ ∈ L with φ ∉ φs, ws (Fintype.card B) n 1 (nrm d φ, miss x U As φ) ≤ 2 * ε') ≤
      PP (Fintype.card B) n d As e ε' cls :=
  ups_of hs hn h1 (Meets d (e := e)) fun _ _ => meets_le
end ProjQuotientTest
