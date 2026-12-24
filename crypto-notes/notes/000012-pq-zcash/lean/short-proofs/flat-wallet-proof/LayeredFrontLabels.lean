import LayeredJoinShapes

/-! The labels of the layered front end. -/
open Finset Module
namespace SampledLists.MaskedFront
open Pt
open UniformProbability (Pr Pr_mono Pr_false)
variable {K W Wr Tm : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
  [Fintype Wr] [DecidableEq Wr] [Fintype Tm] [DecidableEq Tm] {l : ℕ}

variable {p : Prog K Wr Tm}
variable [Algebra BuiltInstances.Z2 K]
lemma lab_lay {S} (L : Lay K W Wr Tm l) (h : ∀ ε ∈ [(1 : ℚ), 2, L.e], ε / Fintype.card K ∈ S) (s) :
    LabS S (L.run p s) :=
  LabS.bind ((BuiltInstances.lab_iter (h _ (by simp)) _ _ _).bind fun _ => LabS.bind
    ((BuiltInstances.lab_iter (h _ (by simp)) _ _ _).bind fun _ => .round (h _ (by simp)) fun _ _ => .ret) fun _ => .ret)
    fun _ => .ret
lemma lab_runsF {S} {Ls : ℕ → Lay K W Wr Tm l} (h : ∀ i, ∀ ε ∈ [(1 : ℚ), 2, (Ls i).e], ε / Fintype.card K ∈ S) :
    ∀ d s, LabS S (runs p Ls d s)
  | 0, _ => .ret
  | d + 1, _ => (lab_lay _ (h d) _).bind (lab_runsF h d)
end SampledLists.MaskedFront
