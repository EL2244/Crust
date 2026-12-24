import MappingClasses.Closed.Realization.Descent
import MappingClasses.Closed.Realization.Amalgam
import MappingClasses.Closed.Realization.SimpleAxis

/-!
# Nielsen realization on a closed surface

A class of finite order contains a homeomorphism of the same order. This is the cyclic case of Fact 6.4, which Section
7.1 cites for closed surfaces too. Our proof needs no metric, and its homeomorphism is a symmetry of a triangulation. It
is enough to show that the lifts of the powers of the class form the fundamental group of an orbifold (`Covering`). As
in the work of Nielsen and Zieschang, there are two cases.

- Some lift is a rotation. Put the puncture at its centre, where the theory of punctured surfaces realizes it. The class
  descends to the quotient, and permutes its cone points. These serve as punctures, and the same theory applies again
  (`Descent`).
- No lift is a rotation. Then a shortest lift has a simple axis (`SimpleAxis`), which cuts the surface into punctured
  pieces. Their quotients fit together (`Amalgam`).
-/

noncomputable section

namespace MappingClasses

open Equiv Orbifold

/-- **Nielsen realization** (Fact 6.4, for a cyclic group and a closed surface). A periodic class generates the deck
group of a branched covering. -/
theorem Triangulation.ClosedPeriodic.nonempty_cover {T : Triangulation} [T.IsClosed] {f : Perm Cusp}
    (periodic : T.ClosedPeriodic f) (hf : IsLift T T f) : Nonempty (Branched.Cover T (T.act f)) := by
  refine IsOrbifoldGroup.nonempty_cover ?_ hf periodic
  by_cases free : ∀ ψ ∈ T.extended f, IsOfFinOrder ψ → ψ = 1
  · obtain ⟨x, reduces⟩ := periodic.exists_reduces hf free
    exact isOrbifoldGroup_of_reduces hf periodic free reduces
  · simp only [not_forall] at free
    obtain ⟨ψ, mem, finite, ne⟩ := free
    exact isOrbifoldGroup_of_torsion hf periodic mem finite ne

end MappingClasses
