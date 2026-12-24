import Choiceless.LowerBound
import Choiceless.Colors.ClassTwo
import Choiceless.Colors.Forms
import Choiceless.Colors.Graphs
/-!
# A little noncommutativity is enough

Theorem 1.3. Each part encodes the systems `𝔏_c` as a grid family of the required kind, and gives a polynomial-time
property that holds exactly when `𝔏_c` is solvable. The lower bound for grid families does the rest.

The encodings are those of Section 9, with two simplifications.

* In the graphs, the two halves of each set `A_v` are consecutive color classes. The paper recognizes the equations and
  their right-hand sides by counting color classes, and here first-order conditions do it.
* In part (b), equations are padded to six terms with zero coefficients, and the tuples that list a color class are
  padded to length `p ^ 5` by repetition. So one arity serves for each purpose.
-/
namespace Choiceless

open IncidenceGraph in
/-- The incidence graphs of the untwisted and the twisted system have small color classes, and only the first graph
describes a solvable system. -/
theorem solvableGraphs_separates : SeparatesGridFamilies 2 {𝔄 | 𝔄.IsGraph ∧ 𝔄.IsColored (2 ^ 17)} solvableGraphs :=
  ⟨32 * 2 ^ 18, fun m _ => ⟨_, _, _, incidenceGraphs m, 0, point 2 0, card_atoms_le,
    ⟨⟨isGraph _, isColored _⟩, (mem_solvableGraphs _).2 untwisted_solvable⟩,
    ⟨⟨isGraph _, isColored _⟩, (mem_solvableGraphs _).not.2 twisted_unsolvable⟩⟩⟩

/-- **Theorem 1.3(a).** -/
theorem colored_graphs : ColoredGraphs := solvableGraphs_separates.not_capturesOn polyTimeProperty_solvableGraphs

/-- The same holds for the structures on the unknowns, whose color classes have groups of class two. -/
theorem solvableForms_separates (p : ℕ) [Fact (1 < p)] :
    SeparatesGridFamilies p {𝔄 | 𝔄.IsColored (p ^ 5) ∧ ∀ x,
      IsPGroup p (𝔄.induce (𝔄.colorClass x)).Aut ∧ Group.nilpotencyClass (𝔄.induce (𝔄.colorClass x)).Aut = 2}
      (solvableForms p) := by
  refine ⟨32 * p ^ 18, fun m _ => ?_⟩
  -- The automorphism group of a color class is a quotient of `H`, in which the boundary of some face survives.
  have groups (c : C₀ p m) (x : Unknown p m) := And.intro (H.isPGroup_quotient (Forms.toAut_surjective c x))
    (H.nilpotencyClass_quotient (Forms.toAut_surjective c x) (Forms.exists_face_acts c x).choose_spec)
  have size : Fintype.card (Unknown p m) ≤ 32 * p ^ 18 * m ^ 3 :=
    (Fintype.card_le_of_injective _ Sum.inl_injective).trans card_atoms_le
  exact ⟨_, _, _, formStructures p m, 0, point p 0, size,
    ⟨⟨Forms.isColored _, groups _⟩, (Forms.mem_solvableForms _).2 untwisted_solvable⟩,
    ⟨⟨Forms.isColored _, groups _⟩, (Forms.mem_solvableForms _).not.2 twisted_unsolvable⟩⟩

/-- **Theorem 1.3(b).** -/
theorem class_two_colors : ClassTwoColors := fun p prime =>
  have := Fact.mk prime
  ⟨forms p, inferInstance, inferInstance, inferInstance,
    (solvableForms_separates p).not_capturesOn polyTimeProperty_solvableForms⟩

/-- Both parts hold if a run that exceeds its bounds is regarded as rejecting. -/
theorem colors_by_cutoff : ColorsByCutoff :=
  ⟨⟨_, polyTimeProperty_solvableGraphs, fun P steps objects ⟨q, poly⟩ =>
      solvableGraphs_separates.not_accepted P steps objects q poly⟩,
    fun p prime => have := Fact.mk prime
      ⟨forms p, inferInstance, inferInstance, inferInstance, _, polyTimeProperty_solvableForms,
        fun P steps objects ⟨q, poly⟩ => (solvableForms_separates p).not_accepted P steps objects q poly⟩⟩

end Choiceless
