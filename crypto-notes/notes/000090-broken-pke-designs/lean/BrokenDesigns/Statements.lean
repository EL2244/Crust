import BrokenDesigns.Definitions

/-!
# What is proved

The paper is an empirical study and has no theorems. Language models graded 603 designs and searched the literature for attacks
on them, and the paper counts the results. Here they are counted again. Each statement but the last two says that a sentence
or a table of the paper is true of the records in `Data`. None says that the records are true of the world.

The main findings come first, and the rest follow the order of the paper. Where the paper says only "many", "more than half" or
"the gap shows up", the statement supplies numbers of its own.
-/

open Finset

namespace BrokenDesigns

open Design Report

/-! ## The main findings

### Breaks fall on special designs -/

/-- **The submissions.** Attacks have broken 37 of the 65 special ones (57%) and 4 of the 60 generic ones (7%). -/
def BrokenSubmissions : Prop :=
  count broken {d ∈ submissions | d.special} = (37, 65) ∧ percent broken {d ∈ submissions | d.special} = 57 ∧
  count broken {d ∈ submissions | d.generic} = (4, 60) ∧ percent broken {d ∈ submissions | d.generic} = 7

/-- **The proposals.** Attacks have broken 70 of the 292 special ones (24%) and 12 of the 186 generic ones (6%). -/
def BrokenProposals : Prop :=
  count broken {d ∈ proposals | d.special} = (70, 292) ∧ percent broken {d ∈ proposals | d.special} = 24 ∧
  count broken {d ∈ proposals | d.generic} = (12, 186) ∧ percent broken {d ∈ proposals | d.generic} = 6

/-- Another 15 special and 8 generic submissions were weakened. If we add them, the rates are 80% and 20%. -/
def WeakenedSubmissions : Prop :=
  #{d ∈ submissions | d.special ∧ d.weakened} = 15 ∧ #{d ∈ submissions | d.generic ∧ d.weakened} = 8 ∧
  percent (fun d => d.broken ∨ d.weakened) {d ∈ submissions | d.special} = 80 ∧
  percent (fun d => d.broken ∨ d.weakened) {d ∈ submissions | d.generic} = 20

/-- The opening example. Rainbow is special and was broken in 2022. MQDSS is generic and had only a protocol flaw. -/
def OpeningExample : Prop :=
  (∃ d ∈ submissions, d.name = "Rainbow" ∧ d.special ∧ d.brokenIn 2022) ∧
  (∃ d ∈ submissions, d.name = "MQDSS" ∧ d.generic ∧ d.outcome = .none ∧ d.flaw)

/-! ### Hindsight -/

/-- Both graders put a name to every submission and to 419 of the 478 proposals. For 70 of the 82 broken proposals, at least
one grader claimed to recall the design's fate. -/
def GradersNamedTheDesigns : Prop :=
  (∀ d ∈ submissions, d.both named) ∧ count (fun d => d.both named) proposals = (419, 478) ∧
  count (fun d => d.first.recallsFate = some .y ∨ d.second.recallsFate = some .y) {d ∈ proposals | d.broken} = (70, 82)

/-- The graders saw a trapdoor or a hint in 18 submissions that they graded generic. For five of
the 18, one grader said yes and the other was unsure. None of the 18 is one of the broken generic submissions. When they all move across the line, the rates
become 45% and 10%. -/
def OverrulingTheGraders : Prop :=
  count broken {d ∈ submissions | d.generic ∧ d.trapdoorOrHint} = (0, 18) ∧
  #{d ∈ submissions | d.generic ∧ d.trapdoorOrHint ∧ ¬ d.both (·.trapdoor = .y) ∧ ¬ d.both (·.hint = .y)} = 5 ∧
  percent broken {d ∈ submissions | d.special ∨ d.trapdoorOrHint} = 45 ∧
  percent broken {d ∈ submissions | d.generic ∧ ¬ d.trapdoorOrHint} = 10

/-- New attacks of 2026, up to September, broke none of the submissions and seven of the proposals. All seven are special.
The three oldest are those that the paper regards as foreshadowed, and the other four date from 2024 and 2025. Only two of the
seven, both among the four, are proposals whose fate neither grader claimed to recall. The paper adds that generic designs fell
that year in a Chinese competition, which is not in the data. -/
def BreaksOf2026 : Prop :=
  #{d ∈ submissions | d.brokenIn 2026} = 0 ∧ #{d ∈ proposals | d.brokenIn 2026} = 7 ∧
  (∀ d ∈ proposals, d.brokenIn 2026 → d.special) ∧
  {d ∈ proposals | d.brokenIn 2026 ∧ d.year < 2024}.image Design.id = {"2020/628", "2020/1141", "2021/1600"} ∧
  #{d ∈ proposals | d.brokenIn 2026 ∧ 2024 ≤ d.year} = 4 ∧
  #{d ∈ proposals | d.brokenIn 2026 ∧ d.both (·.recallsFate = some .n)} = 2 ∧
  ∀ d ∈ proposals, d.brokenIn 2026 → d.both (·.recallsFate = some .n) → 2024 ≤ d.year

/-! ### Generic does not mean safe -/

/-- A third of the generic submissions had some sort of trouble. Many of these had a reduction. -/
def AThirdHadTrouble : Prop :=
  count hadTrouble {d ∈ submissions | d.generic} = (20, 60) ∧
  count (fun d => d.has reduction) {d ∈ submissions | d.generic ∧ d.hadTrouble} = (13, 20)

/-- The generic submissions that use lattices. The data files have no such column, so this list was made by hand from the
descriptions in `code/grades.csv`. -/
def latticeSchemes : List String := [
  -- Learning with errors or with rounding, and short integer solutions
  "CRYSTALS-Dilithium", "CRYSTALS-Kyber", "Ding Key Exchange", "EMBLEM and R.EMBLEM", "FrodoKEM", "GCKSign", "HAETAE",
  "HILA5", "HuFu", "KCL (OKCN/AKCN/CNKE)", "KINDI", "LAC", "LIMA", "Lizard / RLizard", "LOTUS", "NCC-Sign", "NewHope",
  "qTESLA", "Raccoon", "Round2", "SABER", "SMAUG", "ThreeBears", "TiGER", "Titanium",
  -- NTRU
  "Falcon", "NTRU Prime", "NTRU+", "NTRU-HRSS-KEM", "NTRUEncrypt", "pqNTRUSign", "SOLMAE"]

/-- More than half of the generic submissions use lattices. (HAETAE entered two competitions.) -/
def MostUseLattices : Prop := count (fun d => d.name ∈ latticeSchemes) {d ∈ submissions | d.generic} = (33, 60)

/-! ## Section 2: what we counted -/

/-- The competitions had 69, 16 and 40 submissions, or 125 in all. There are 478 proposals, from 2005 to 2025. -/
def Samples : Prop :=
  competitions.map (fun s => #{d ∈ submissions | d.sample = s}) = [69, 16, 40] ∧ #submissions = 125 ∧
  #proposals = 478 ∧ ∀ d ∈ proposals, 2005 ≤ d.year ∧ d.year ≤ 2025

/-- The five examples on the scale have the grades 1 to 5. -/
def Scale : Prop :=
  ∀ e ∈ [("FrodoKEM", 1), ("HQC", 2), ("MQDSS", 3), ("Rainbow", 4), ("WalnutDSA", 5)],
    ∃ d ∈ submissions, d.name = e.1 ∧ d.grade = e.2

/-- The two answers fell on the same side of the line for 95% of the designs. -/
def GradersAgree : Prop := percent sameSide designs = 95

/-! ## Section 3: more on the gap -/

/-- The gap shows up separately in each competition. The 20 + 3 breaks in the first are those that Appendix A compares with
Bernstein's count. -/
def GapInEachCompetition : Prop :=
  competitions.map (fun s => count broken {d ∈ submissions | d.sample = s ∧ d.special}) = [(20, 35), (5, 8), (12, 22)] ∧
  competitions.map (fun s => count broken {d ∈ submissions | d.sample = s ∧ d.generic}) = [(3, 34), (1, 8), (0, 18)]

/-- The broken designs of each grade: the submissions, as in Figure 1, and the proposals, as in the table of Section 3. -/
def ByGrade : Prop :=
  [1, 2, 3, 4, 5].map (fun g => count broken {d ∈ submissions | d.grade = g}) =
    [(0, 6), (3, 39), (1, 15), (23, 47), (14, 18)] ∧
  [1, 2, 3, 4, 5].map (fun g => count broken {d ∈ proposals | d.grade = g}) =
    [(0, 22), (3, 99), (9, 65), (46, 190), (24, 102)] ∧
  [1, 2, 3, 4, 5].map (fun g => percent broken {d ∈ proposals | d.grade = g}) = [0, 3, 14, 24, 24]

/-- AIMer, Enhanced pqsigRM and HAETAE entered two competitions. With each name counted once, 36 of 63 special submissions
are broken and 4 of 59 generic ones, which is again 57% and 7%. -/
def EnteredTwice : Prop :=
  (∀ n ∈ ["AIMer", "Enhanced pqsigRM", "HAETAE"], #{d ∈ submissions | d.name = n} = 2) ∧
  #({d ∈ submissions | d.special ∧ d.broken}.image name) = 36 ∧ #({d ∈ submissions | d.special}.image name) = 63 ∧
  #({d ∈ submissions | d.generic ∧ d.broken}.image name) = 4 ∧ #({d ∈ submissions | d.generic}.image name) = 59

/-- For half of the special proposals, no analysis by anyone but their authors was found. -/
def HalfUnexamined : Prop := rate (fun d => ¬ d.analyzed) {d ∈ proposals | d.special} = 1 / 2

/-- Of the 37 broken special submissions, 32 had failed by the end of the year following their submission. -/
def BreaksComeQuickly : Prop :=
  count (fun d => ∃ y ∈ d.attackYear, y ≤ d.year + 1) {d ∈ submissions | d.special ∧ d.broken} = (32, 37)

/-! ## Section 4: how generic designs failed -/

/-- Four generic submissions were broken, and three of them are marked as close calls. GCKSign and RQC were broken as proposals
too, RQC under a second name. Without that name, the two samples together have fourteen different broken generic designs. -/
def BrokenGenericDesigns : Prop :=
  {d ∈ submissions | d.generic ∧ d.broken}.image name = {"Lepton", "RQC", "Ouroboros-R", "GCKSign"} ∧
  {d ∈ submissions | d.generic ∧ d.broken ∧ d.remark}.image name = {"RQC", "Ouroboros-R", "GCKSign"} ∧
  {"GCKSign", "RQC and HQC (only RQC is broken)"} ⊆ {d ∈ proposals | d.generic ∧ d.broken}.image name ∧
  #({d ∈ designs | d.generic ∧ d.broken}.image name \ {"RQC and HQC (only RQC is broken)"}) = 14

/-- Protocol flaws were found in 10 generic and 6 special submissions. -/
def ProtocolFlaws : Prop :=
  count flaw {d ∈ submissions | d.generic} = (10, 60) ∧ count flaw {d ∈ submissions | d.special} = (6, 65)

/-! ## Section 5: how much of this is hindsight? -/

/-- Only 26 proposals were unknown to both graders, and none of them is broken. Among those whose fate neither grader claimed
to recall, 10 of 161 special ones are broken, and 2 of 102 generic ones. -/
def UnfamiliarProposals : Prop :=
  count broken {d ∈ proposals | d.both (¬ ·.named)} = (0, 26) ∧
  count broken {d ∈ proposals | d.both (·.recallsFate = some .n) ∧ d.special} = (10, 161) ∧
  count broken {d ∈ proposals | d.both (·.recallsFate = some .n) ∧ d.generic} = (2, 102)

/-- When 2026 began, 403 proposals were unbroken, and 229 of them were special. The paper regards three of that year's seven
breaks as foreshadowed. Set any three of the seven aside, and draw four of the other 400 proposals at random. To the nearest
percent, the probability that all four are special is one in ten. If the four are drawn from the 82 proposals of 2024 and 2025,
the years of the four that fell, it is 12%. -/
def OneInTen : Prop :=
  let standing := {d ∈ proposals | ¬ d.broken ∨ d.brokenIn 2026}
  let recent := {d ∈ standing | 2024 ≤ d.year}
  count special standing = (229, 403) ∧
  (∀ foreshadowed ⊆ {d ∈ proposals | d.brokenIn 2026}, #foreshadowed = 3 →
    percent (fun four => ∀ d ∈ four, d.special) ((standing \ foreshadowed).powersetCard 4) = 10) ∧
  count special recent = (49, 82) ∧ percent (fun four => ∀ d ∈ four, d.special) (recent.powersetCard 4) = 12

/-! ## Section 6: what the count cannot tell us -/

/-- Special proposals were broken 3.7 times as often as generic ones. If they are compared only within each of the 29
families, and the comparisons are pooled, the ratio is 2.2. Eight families have only special proposals. Without the two
families that collect the leftovers, the ratio is 1.7. -/
def WithinFamilies : Prop :=
  let families := proposals.image family
  let members (f : Option Family) := {d ∈ proposals | d.family = f}
  |riskRatio proposals - 3.7| < 0.05 ∧ #families = 29 ∧ |mantelHaenszel families members - 2.2| < 0.05 ∧
  #{f ∈ families | ∀ d ∈ members f, d.special} = 8 ∧
  |mantelHaenszel (families \ {some .other, some .«other multivariate»}) members - 1.7| < 0.05

/-- If every proposal in the families of factoring and discrete logarithms counted as broken, the rates would be 32% and 24%. -/
def CountingShor : Prop :=
  let fails (d : Design) : Bool :=
    d.broken ∨ d.family = some .«factoring-based» ∨ d.family = some .«discrete-log/pairing/class group»
  percent fails {d ∈ proposals | d.special} = 32 ∧ percent fails {d ∈ proposals | d.generic} = 24

/-- In the two samples together, 10 of the 154 generic designs that use a ring or an extension field were broken, and 6 of the
other 92. None of the 28 designs of grade 1 was broken, but at the rate of the other generic ones we would expect only two. -/
def Rings : Prop :=
  count broken {d ∈ designs | d.generic ∧ d.has ring} = (10, 154) ∧
  count broken {d ∈ designs | d.generic ∧ ¬ d.has ring} = (6, 92) ∧
  count broken {d ∈ designs | d.grade = 1} = (0, 28) ∧
  round (28 * rate broken {d ∈ designs | d.generic ∧ d.grade ≠ 1}) = 2

/-! ## Section 7: advice -/

/-- The graders saw a trapdoor or a hint, and no reduction, in 68 submissions. Half of them are broken, and another 15 are
weakened. -/
def DisguisesAndHints : Prop :=
  count broken {d ∈ submissions | d.trapdoorOrHint ∧ ¬ d.has reduction} = (34, 68) ∧
  count weakened {d ∈ submissions | d.trapdoorOrHint ∧ ¬ d.has reduction} = (15, 68)

/-! ## Appendix A: method -/

/-- The submissions and 84 of the proposals were also graded in another run, in which 4 of the submissions changed sides. -/
def OtherRun : Prop :=
  (∀ d ∈ submissions, d.both (·.otherGrade.isSome)) ∧ #{d ∈ proposals | d.both (·.otherGrade.isSome)} = 84 ∧
  #{d ∈ submissions | d.specialInOtherRun ≠ d.special} = 4

/-- Signatures from hash functions and block ciphers landed anywhere from 2 to 5. pqNTRUSign has grade 2 as a submission and
4 as a proposal. -/
def Oddities : Prop :=
  ∀ e ∈ [("nist2017-sphincs+", 2), ("nist2023-faest", 3), ("nist2017-picnic", 4), ("nist2023-aimer", 5),
    ("nist2017-pqntrusign", 2), ("2017/995", 4)], ∃ d ∈ designs, d.id = e.1 ∧ d.grade = e.2

/-- The 33 submissions of 2017 that are broken in Tables 6.1.1 and 6.1.2 of Bernstein's paper (ePrint 2023/1838). -/
def bernsteinsList : List String := [
  "BIG QUAKE", "CFPKM", "Compact LWE", "DAGS", "DME", "DRS", "Edon-K", "EMBLEM and R.EMBLEM", "Giophantus", "Guess Again",
  "HILA5", "HK17", "LAKE", "LEDAkem", "LEDApkc", "Lepton", "LOCKER", "LUOV", "McNie", "NTS-KEM", "Ouroboros-R", "Picnic",
  "pqsigRM", "RaCoSS", "Rainbow", "RankSign", "RLCE-KEM", "Round2", "RQC", "RVB", "SIKE", "SRTPI", "WalnutDSA"]

/-- Of those 33, 27 are among the 35 special submissions of 2017 and 6 among the 34 generic ones. -/
def BernsteinsCount : Prop :=
  count (fun d => d.name ∈ bernsteinsList) {d ∈ submissions | d.sample = .«NIST 2017» ∧ d.special} = (27, 35) ∧
  count (fun d => d.name ∈ bernsteinsList) {d ∈ submissions | d.sample = .«NIST 2017» ∧ d.generic} = (6, 34) ∧
  {d ∈ submissions | d.sample = .«NIST 2017» ∧ d.generic ∧ d.name ∈ bernsteinsList}.image name =
    {"EMBLEM and R.EMBLEM", "HILA5", "Lepton", "Ouroboros-R", "Round2", "RQC"}

/-! ## Appendix B: other ways of counting -/

/-- The rows of Table 1, each with its way of counting and its printed cells. -/
def table1 : List (Comparison × List (ℕ × ℕ × ℤ)) := [
  -- Broken
  (mainCount,
    [(37, 65, 57), (4, 60, 7), (70, 292, 24), (12, 186, 6)]),
  -- Broken by an attack that is polynomial or was run
  ({ mainCount with failed d := d.broken ∧ (.polynomial ∈ d.attack ∨ .run ∈ d.attack) },
    [(29, 65, 45), (0, 60, 0), (52, 292, 18), (7, 186, 4)]),
  -- Has a polynomial or quasi-polynomial attack
  ({ mainCount with failed d := .polynomial ∈ d.attack ∨ .«quasi-polynomial» ∈ d.attack },
    [(12, 65, 18), (2, 60, 3), (34, 292, 12), (5, 186, 3)]),
  -- Broken or weakened
  ({ mainCount with failed d := d.broken ∨ d.weakened },
    [(52, 65, 80), (12, 60, 20), (84, 292, 29), (20, 186, 11)]),
  -- Broken, weakened or has a protocol flaw
  ({ mainCount with failed := hadTrouble },
    [(54, 65, 83), (20, 60, 33), (90, 292, 31), (27, 186, 15)]),
  -- Broken, leaving out entries with a remark
  ({ mainCount with takesPart d := ¬ d.remark },
    [(30, 40, 75), (1, 46, 2), (56, 244, 23), (5, 165, 3)]),
  -- Broken, where the graders chose the same side
  ({ mainCount with takesPart := sameSide },
    [(37, 64, 58), (4, 58, 7), (68, 275, 25), (11, 174, 6)]),
  -- Broken, with the grades of the other run
  ({ mainCount with feature := specialInOtherRun },
    [(36, 61, 59), (5, 64, 8), (70, 293, 24), (12, 185, 6)]),
  -- Broken, with every trapdoor or hint called special
  ({ mainCount with feature d := d.special ∨ d.trapdoorOrHint },
    [(37, 83, 45), (4, 42, 10), (72, 337, 21), (10, 141, 7)])]

/-- **Table 1** is correct. -/
def Table1 : Prop := ∀ r ∈ table1, r.1.row = r.2

/-- The gap shows up in every row of Table 1: in both samples, special designs failed more than twice as often. -/
def GapInEveryRow : Prop := ∀ r ∈ table1, r.1.Gap 2 submissions ∧ r.1.Gap 2 proposals

/-- The rows of Table 2, which put another feature in the place of being special. -/
def table2 : List (Comparison × List (ℕ × ℕ × ℤ)) := [
  -- Special (grade 4 or 5)
  (mainCount,
    [(37, 65, 57), (4, 60, 7), (70, 292, 24), (12, 186, 6)]),
  -- No reduction from an older, generic problem
  ({ mainCount with feature d := ¬ d.has reduction },
    [(39, 87, 45), (2, 38, 5), (80, 380, 21), (2, 98, 2)]),
  -- Hidden structure or extra information
  ({ mainCount with feature := trapdoorOrHint },
    [(34, 74, 46), (7, 51, 14), (63, 296, 21), (19, 182, 10)]),
  -- Public key not close to uniform
  ({ mainCount with feature d := ¬ d.has uniformKey },
    [(30, 53, 57), (11, 72, 15), (68, 300, 23), (14, 178, 8)]),
  -- Relations of low degree
  ({ mainCount with feature d := d.has lowDegree },
    [(28, 57, 49), (13, 68, 19), (58, 225, 26), (24, 253, 9)]),
  -- Problem under eight years old
  ({ mainCount with feature d := d.mean age < 8 },
    [(33, 70, 47), (8, 55, 15), (74, 355, 21), (8, 123, 7)]),
  -- Secret acts as a group element
  ({ mainCount with feature d := d.has groupAction },
    [(4, 9, 44), (37, 116, 32), (24, 79, 30), (58, 399, 15)]),
  -- No noise
  ({ mainCount with feature d := ¬ d.has noise },
    [(17, 47, 36), (24, 78, 31), (50, 266, 19), (32, 212, 15)]),
  -- A ring or an extension field
  ({ mainCount with feature d := d.has ring },
    [(25, 80, 31), (16, 45, 36), (50, 297, 17), (32, 181, 18)])]

/-- **Table 2** is correct. -/
def Table2 : Prop := ∀ r ∈ table2, r.1.row = r.2

/-- Every design credited with a reduction is generic. -/
def ReductionImpliesGeneric : Prop := ∀ d ∈ designs, d.has reduction → d.generic

/-! ## Not in the paper: how many records could be wrong?

Here a way of counting stands for a corrected version of the data. A correction may move a design to the other side, change
whether it is broken, do both, or leave it out. It may not add a design that the sample missed. -/

/-- The designs in `S` that a way of counting treats differently from the main count. -/
def Comparison.corrections (c : Comparison) (S : Finset Design) : Finset Design :=
  {d ∈ S | ¬ c.takesPart d ∨ c.feature d ≠ d.special ∨ c.failed d ≠ d.broken}

/-- After any `n` corrections, special designs are still broken more than `k` times as often as generic ones. After `n + 1`
they need not be. -/
def Withstands (S : Finset Design) (k n : ℕ) : Prop :=
  (∀ c : Comparison, #(c.corrections S) ≤ n → c.Gap k S) ∧ ∃ c : Comparison, #(c.corrections S) = n + 1 ∧ ¬ c.Gap k S

/-- Special designs remain broken more than twice as often if any 12 of the 125 submissions were recorded wrongly, or any 9 of
the 478 proposals. Some gap remains, however slight, even if 23 submissions or 24 proposals were. -/
def RoomForError : Prop :=
  Withstands submissions (k := 2) (n := 12) ∧ Withstands proposals (k := 2) (n := 9) ∧
  Withstands submissions (k := 1) (n := 23) ∧ Withstands proposals (k := 1) (n := 24)

/-- More records than that carry a remark on a close call: 39 submissions and 69 proposals. Decide their outcomes against
the finding, so that a special design with a remark is unbroken and a generic one is broken. A gap remains in both samples, but
it is a factor of less than two. -/
def CloseCalls : Prop :=
  let against := { mainCount with failed d := if d.special then d.broken ∧ ¬ d.remark else d.broken ∨ d.remark }
  count remark submissions = (39, 125) ∧ count remark proposals = (69, 478) ∧
  against.row = [(30, 65, 46), (15, 60, 25), (56, 292, 19), (26, 186, 14)] ∧
  ∀ S ∈ [submissions, proposals], against.Gap 1 S ∧ ¬ against.Gap 2 S

end BrokenDesigns
