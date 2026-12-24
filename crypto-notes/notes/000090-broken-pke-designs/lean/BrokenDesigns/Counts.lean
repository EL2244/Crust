import BrokenDesigns.Statements

/-!
# The counts

These statements are about a finite list, and the proof of each is to go through the list. `decide +kernel` has Lean's kernel
do that, starting from the two graders' separate answers. It relies on no compiled code.
-/

namespace BrokenDesigns

/-! ## The main findings -/

theorem broken_submissions : BrokenSubmissions := by unfold BrokenSubmissions; decide +kernel
theorem broken_proposals : BrokenProposals := by unfold BrokenProposals; decide +kernel
theorem weakened_submissions : WeakenedSubmissions := by unfold WeakenedSubmissions; decide +kernel
theorem opening_example : OpeningExample := by unfold OpeningExample; decide +kernel
theorem graders_named_the_designs : GradersNamedTheDesigns := by unfold GradersNamedTheDesigns; decide +kernel
theorem overruling_the_graders : OverrulingTheGraders := by unfold OverrulingTheGraders; decide +kernel
theorem breaks_of_2026 : BreaksOf2026 := by unfold BreaksOf2026; decide +kernel
theorem a_third_had_trouble : AThirdHadTrouble := by unfold AThirdHadTrouble; decide +kernel
theorem most_use_lattices : MostUseLattices := by unfold MostUseLattices; decide +kernel

/-! ## The other counts in the text -/

theorem samples : Samples := by unfold Samples; decide +kernel
theorem scale : Scale := by unfold Scale; decide +kernel
theorem graders_agree : GradersAgree := by unfold GradersAgree; decide +kernel
theorem gap_in_each_competition : GapInEachCompetition := by unfold GapInEachCompetition; decide +kernel
theorem by_grade : ByGrade := by unfold ByGrade; decide +kernel
theorem entered_twice : EnteredTwice := by unfold EnteredTwice; decide +kernel
theorem half_unexamined : HalfUnexamined := by unfold HalfUnexamined; decide +kernel
theorem breaks_come_quickly : BreaksComeQuickly := by unfold BreaksComeQuickly; decide +kernel
theorem broken_generic_designs : BrokenGenericDesigns := by unfold BrokenGenericDesigns; decide +kernel
theorem protocol_flaws : ProtocolFlaws := by unfold ProtocolFlaws; decide +kernel
theorem unfamiliar_proposals : UnfamiliarProposals := by unfold UnfamiliarProposals; decide +kernel
theorem counting_shor : CountingShor := by unfold CountingShor; decide +kernel
theorem rings : Rings := by unfold Rings; decide +kernel
theorem disguises_and_hints : DisguisesAndHints := by unfold DisguisesAndHints; decide +kernel
theorem other_run : OtherRun := by unfold OtherRun; decide +kernel
theorem oddities : Oddities := by unfold Oddities; decide +kernel
theorem bernsteins_count : BernsteinsCount := by unfold BernsteinsCount; decide +kernel
theorem reduction_implies_generic : ReductionImpliesGeneric := by unfold ReductionImpliesGeneric; decide +kernel
theorem close_calls : CloseCalls := by unfold CloseCalls; decide +kernel

end BrokenDesigns
