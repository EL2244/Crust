# Which public-key designs get broken: a recount in Lean

The paper is an empirical study and has no theorems. What can be proved is that its numbers follow from its data. This project holds all 603 records, defines the paper's notions on them, and proves the counts, rates and tables that the paper draws from them. It starts from the two graders' separate answers. It uses Lean 4.34.1 and Mathlib, and only Lean's three standard axioms.

**Lean does not check the records.** Language models graded the designs and searched for the attacks. Whether a design was really broken, whether an attack was missed and how far hindsight swayed the grades are questions about the world. Nothing here bears on the security of any design.

## What to read

[Record](BrokenDesigns/Record.lean) says what is recorded about a design, [Definitions](BrokenDesigns/Definitions.lean) has the paper's notions, and [Statements](BrokenDesigns/Statements.lean) its claims. They come to about 580 lines, and take from Mathlib only finite sets, rational numbers and rounding. Each statement `FooBar` is proved by the theorem `foo_bar`.

[Data](BrokenDesigns/Data.lean) has a line for each record, and need not be read. [A short program](BrokenDesigns/Transcribe.lean) writes it from the paper's two CSV files. The kernel does not look at those files. [A test](BrokenDesigns/Transcribed.lean) runs the program whenever Data is compiled, and fails if its output differs.

| In the paper | In Lean |
|-|-|
| 57% against 7%, and 24% against 6% | `BrokenSubmissions`, `BrokenProposals` |
| Sections 1 and 2 | `OpeningExample`, `Samples`, `Scale`, `GradersAgree` |
| Section 3, with the counts in Figure 1 | `WeakenedSubmissions`, `GapInEachCompetition`, `ByGrade`, `EnteredTwice`, `HalfUnexamined`, `BreaksComeQuickly` |
| Section 4 | `BrokenGenericDesigns`, `ProtocolFlaws`, `AThirdHadTrouble` |
| Section 5 | `GradersNamedTheDesigns`, `OverrulingTheGraders`, `UnfamiliarProposals`, `BreaksOf2026`, `OneInTen` |
| Section 6, with the ratios of Appendix A | `MostUseLattices`, `WithinFamilies`, `CountingShor`, `Rings` |
| Section 7 | `DisguisesAndHints` |
| Appendices | `OtherRun`, `Oddities`, `BernsteinsCount`, `Table1`, `GapInEveryRow`, `Table2`, `ReductionImpliesGeneric` |
| Not in the paper | `RoomForError`, `CloseCalls` |

Most proofs are one line, in which the kernel goes through the records. Two statements have too many cases for that, and need an argument: `OneInTen`, in [Hindsight](BrokenDesigns/Hindsight.lean), and `RoomForError`, in [Corrections](BrokenDesigns/Corrections.lean). [Tests](BrokenDesigns/Tests.lean) checks the listed grades against the graders' answers, and the outcomes against the kinds of attack where those are recorded. [Families](BrokenDesigns/Families.lean) shows that the Mantel–Haenszel formula returns the common risk ratio of the strata when they have one, with an example from the records. [Tables](BrokenDesigns/Tables.lean) has a feature that shows no gap, and Hindsight shows that a rate is a probability under Mathlib's uniform distribution.

## What is added to the paper

- **Names given by hand.** The data do not say which submissions use lattices, so `MostUseLattices` depends on a list of names compiled by hand. A search of the descriptions in `code/counts.py` finds the same designs. `BernsteinsCount` takes its 33 names from Bernstein's tables. `BrokenGenericDesigns` counts distinct names, and treats the proposal "RQC and HQC" as the submission RQC. For the signatures from hash functions and block ciphers, `Oddities` names one design for each grade from 2 to 5.
- **Exact numbers for inexact sentences.** Of the 60 generic submissions, 33 use lattices ("more than half"). Of the 20 that had trouble, 13 had a reduction ("many"). The gap in every row of Table 1 is a factor of more than two, and the gap in each competition is given by its counts.
- **The room for error.** Special designs are still broken more than twice as often if any 12 of the 125 submissions, or any 9 of the 478 proposals, were recorded wrongly. Even if 23 submissions or 24 proposals were recorded wrongly, some gap remains, however slight. None of the four numbers can be raised. They are smaller than 39 and 69, the numbers of records with a remark on a close call. If the outcomes of all those records are decided against the finding, the rates are 46% against 25%, and 19% against 14%. Designs that the samples missed are not covered.

## What is left out

The data do not cover the two Chinese competitions or the earlier versions of the test on 2026, and do not say what ten outcomes were before the paper revised them. Lean is not given the columns of prose, so it does not check whether the names that the graders gave were right, which breaks of 2026 were foreshadowed, what caused each generic break (Section 4) or which proposals the new isogeny algorithm bears on (Section 6). Also left out are the names in Figure 1, most remarks on single designs, the attacks that the paper cites, and its judgments and advice.

To check these proofs, run `python3 check.py broken-pke-designs` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
