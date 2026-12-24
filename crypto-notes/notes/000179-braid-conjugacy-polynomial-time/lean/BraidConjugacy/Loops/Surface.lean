import BraidConjugacy.Circle.FirstCrossing
import BraidConjugacy.Braids.Intervals
import BraidConjugacy.Loops.Invariance
import BraidConjugacy.Loops.Tree

/-!
# The free group is the group of a surface

The folder `Circle` is about any circularly ordered group in which two loops have finitely many crossings and no loop
has finite order. The group of loops is such a group, and braids preserve its order.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

instance : SurfaceGroup F where
  pow_left_injective := IsMulTorsionFree.pow_left_injective
  finite_crossings := finite_crossings_loops

instance : PreservesOrder Braid F := ⟨Braid.strictMono⟩

/-- Finitely many loops among the first `n` pegs have length at most `N`. -/
theorem finite_norm_le (n N : ℕ) : {x : F | x ∈ Fr 0 n ∧ x.norm ≤ N}.Finite := by
  refine ((List.finite_length_le (Fin n × Bool) N).image fun w => mk (w.map fun l => (l.1.val, l.2))).subset fun x hx => ?_
  refine ⟨x.toWord.attach.map fun l => (⟨l.1.1, (mem_Fr_iff.1 hx.1 _ l.2).2⟩, l.1.2), ?_, ?_⟩
  · simpa [FreeGroup.norm] using hx.2
  · simp only [List.map_map]
    exact (congrArg mk x.toWord.attach_map_subtype_val).trans (mk_toWord (x := x))

end BraidConjugacy
