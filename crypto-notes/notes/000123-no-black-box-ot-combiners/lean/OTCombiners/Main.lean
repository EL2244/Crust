import OTCombiners.RandomOracle
import OTCombiners.Converse
import OTCombiners.Sanity.Circuits
import OTCombiners.Sanity.InTheClear
import OTCombiners.Sanity.Integrable
import OTCombiners.Sanity.WithHash
/-!
# Two oblivious transfers cannot be combined as black boxes

This file imports everything. The proof is best read in this order.

1. `Conversation`: if heavy items are published, the views are almost independent, and that is not an OT.
2. `Attack`: with the announcements, every protocol becomes such a conversation, which both adversaries can follow.
3. `Candidates`: a candidate stays secure against an adversary that inverts only the others.
4. `ChoosingTheOracle`, `Impossibility` and `RandomOracle`: one oracle has both properties, so there is no combiner.
5. `Converse`: the combiners that do exist.

The files in `Sanity` test the definitions.
-/
namespace OTCombiners

/-- **Theorem 7.1 and Proposition 7.4.** -/
theorem which_combiners_exist : WhichCombinersExist := fun m 𝒜 ℬ h𝒜 hℬ =>
  ⟨fun combiner cover => no_combiner_if_covered m 𝒜 ℬ h𝒜 hℬ cover (combiner twoMessages twoMessages_isPolyTime),
    combiner_of_not_cover h𝒜 hℬ⟩

/-- This is Theorem 7.1 for one candidate, which may be broken when `p` attacks but not when the other party does. -/
theorem no_unconditional_guarantee_can_be_added : NoUnconditionalGuaranteeCanBeAdded := by
  rintro p ⟨C, fast, secure⟩
  let tolerated (q : Party) : Set (Finset (Fin 1)) := {J | q = p ∨ J = ∅}
  have closed (q) : IsAdversaryStructure (tolerated q) :=
    ⟨⟨∅, .inr rfl⟩, fun S T sub hS => hS.imp_right fun empty : S = ∅ => Finset.subset_empty.1 (empty ▸ sub)⟩
  have cover : Cover (tolerated .alice) (tolerated .bob) := by
    cases p
    exacts [⟨Finset.univ, .inl rfl, ∅, .inr rfl, Finset.union_empty _⟩,
      ⟨∅, .inr rfl, Finset.univ, .inl rfl, Finset.empty_union _⟩]
  refine no_combiner_if_covered 1 _ _ (closed _) (closed _) cover ⟨C, fast, fun old correct Z => ?_⟩
  have reduce (q) (breaks : (C.run (call old)).BrokenBy q Z) : broken old Z ∉ tolerated q :=
    let ⟨role, all⟩ := secure old correct q Z breaks
    not_or.2 ⟨role, all ▸ Finset.univ_nonempty.ne_empty⟩
  exact ⟨reduce _, reduce _⟩

end OTCombiners
