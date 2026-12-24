import AaronsonAmbainis.Basics.Uniform
import AaronsonAmbainis.Statements.DisjointSupports

/-!
# Tests of the hypotheses and the conclusion of Theorem 9.1

There are two indices and one coordinate. The functions `a k` and `b k` are both the indicator that the coordinate is `k`.
-/

noncomputable section
namespace AaronsonAmbainis.Sanity
open ProductSpace (uniform)

/-- The indicator that the only coordinate is `k`. -/
def valueIs (k : Bool) (x : uniform Unit Bool) : ℝ := if x () = k then 1 else 0

/-- The hypotheses of all three parts can be met, by functions that do not vanish. -/
theorem separation_hypotheses_can_be_met : (∀ k, DegreeAtMost 1 (valueIs k)) ∧
    (∀ k, SupportIsUnionOfSubcubes 1 (valueIs k)) ∧ HaveDisjointSupports valueIs valueIs ∧ ∀ k, ∃ x, valueIs k x ≠ 0 := by
  refine ⟨fun k => .reads {()} le_rfl fun x z agree => ?_, fun k x nonzero => ⟨{()}, le_rfl, fun z agree => ?_⟩,
    fun k j lt x => ?_, fun k => ⟨fun _ => k, by simp [valueIs]⟩⟩
  · simp only [valueIs, agree () (Finset.mem_singleton_self _)]
  · simpa only [valueIs, agree () (Finset.mem_singleton_self _)] using nonzero
  · by_cases h : x () = k <;> simp [valueIs, h, lt.ne]

/-- The conclusion demands what it should: a tree that separates these functions reads the coordinate on every input. -/
theorem separation_forces_query {t : QueryTree (uniform Unit Bool) Bool} (separates : t.Separates valueIs valueIs)
    (x : uniform Unit Bool) : 1 ≤ t.queries x := by
  refine le_trans (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun none => ?_)) (t.card_queried_le x)
  have active (k : Bool) : ∃ z ∈ t.leaf x, valueIs k z ≠ 0 :=
    ⟨fun _ => k, fun i hi => absurd hi (none ▸ Finset.notMem_empty i), by simp [valueIs]⟩
  exact absurd ((separates x true (active _) (active _)).symm.trans (separates x false (active _) (active _))) (by decide)

end AaronsonAmbainis.Sanity
