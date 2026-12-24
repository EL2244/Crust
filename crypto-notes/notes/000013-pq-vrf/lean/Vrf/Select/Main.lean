import Vrf.Select.Proof.Digests
import Vrf.Select.Proof.TieTop
import Vrf.Select.Proof.ClassicalTop
import Vrf.Select.Proof.ExpandTop
import Vrf.Select.Proof.GrindPage
/-! # Selection, chains of digests, expansion, and grinding by a cipher -/
namespace Vrf.Select
theorem tuplesAfter : TuplesAfter := tuplesAfter_of coreTuples
theorem tuples : Tuples := tuples_of tuplesAfter
theorem tuplesPlain : TuplesPlain := tuplesPlain_of tuplesAfter
theorem digests : Digests := digests_of coreApart
theorem digestsShared : DigestsShared := digestsShared_of coreShared
theorem digestsAfter : DigestsAfter True chainBound ∧ DigestsAfter False sharedBound :=
  ⟨digestsAfter_of (fun _ _ _ _ _ _ => by unfold chainBound; positivity) coreApart,
    digestsAfter_of (fun _ _ _ _ _ _ => by unfold sharedBound; positivity) coreShared⟩
/-- The selection lemma. -/
theorem selection : Tuples ∧ TuplesPlain ∧ TuplesAfter ∧ Sides := ⟨tuples, tuplesPlain, tuplesAfter, sides⟩
/-- The chain lemma. -/
theorem chains : Digests ∧ DigestsAt ∧ DigestsShared ∧ DigestsClassical ∧ DigestsAfter True chainBound ∧
    DigestsAfter False sharedBound := ⟨digests, digestsAt, digestsShared, digestsClassical, digestsAfter⟩
/-- The expansion lemma. -/
theorem expansion : ExpandHash ∧ ExpandPoints ∧ ExpandCipher ∧ ExpandAt ∧ ExpandShare ∧ ExpandEach :=
  ⟨expandHash, expandPoints, expandCipher, expandAt, expandShare, expandEach⟩
theorem grinding : GrindLaw ∧ GrindCounts ∧ GrindShare ∧ GrindAt ∧ PairShare ∧ GrindDigests ∧ GrindShared ∧ GrindPage :=
  ⟨grindLaw, grindCounts, grindShare, grindAt, pairShare, grindDigests digests, grindShared digestsShared,
    grindPage (grindDigests digests)⟩
theorem grindingAny : GrindAtAny ∧ GrindPageAny := ⟨grindAtAny, grindPageAny (grindDigests digests)⟩
end Vrf.Select
