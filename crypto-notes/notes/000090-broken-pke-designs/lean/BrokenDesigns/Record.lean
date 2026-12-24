/-!
# What is recorded about a design

A record joins a line of `code/designs.csv` to the same line of `code/grades.csv`, and each comment below names the column.
Of a column of prose, it keeps only whether the cell is empty. Most columns that no count uses are left out.
-/

namespace BrokenDesigns

/-- A grader's answer to a question: yes, no or unclear. -/
inductive Answer | y | n | u
  deriving DecidableEq

/-- What one grader, a language model, said about a design. The questions are in `code/instructions.txt`. -/
structure Report where
  /-- `STRUCT`: its place on the scale of Section 2, from 1 to 5. -/
  grade : Nat
  /-- `RED`: is there a reduction from an older, generic problem? -/
  reduction : Answer
  /-- `NOISE`: does the problem have noise? -/
  noise : Answer
  /-- `DENSE`: is the public key close to uniform? -/
  uniformKey : Answer
  /-- `PLANT`: does the public key hide a special object? -/
  trapdoor : Answer
  /-- `RING`: does the design use a ring or an extension field? -/
  ring : Answer
  /-- `HINT`: is extra information about the secret published? -/
  hint : Answer
  /-- `SYM`: does the secret act as a group element? -/
  groupAction : Answer
  /-- `LOWDEG`: are there relations of low degree? -/
  lowDegree : Answer
  /-- `AGE`: how many years old was the problem at the time of the proposal? -/
  age : Nat
  /-- `rec`: whether the grader put a name to the design. -/
  named : Bool
  /-- `knows`: does the grader recall its fate? This was asked only about the proposals. -/
  recallsFate : Option Answer
  /-- `OTHER_STRUCT`: the grade from another run, if the design was in that run. -/
  otherGrade : Option Nat
  deriving DecidableEq

/-- Where a design was found: in one of three competitions, or on ePrint. -/
inductive Sample | «NIST 2017» | «Korea 2022» | «NIST 2023» | ePrint
  deriving DecidableEq

/-- What happened to a design. `none` means only that a search of ePrint found no attack that breaks or weakens it. -/
inductive Outcome | broken | weakened | none
  deriving DecidableEq

/-- What a source says of an attack. `run` means that it was run on proposed parameters. -/
inductive Attack | polynomial | «quasi-polynomial» | run | practical
  deriving DecidableEq

/-- The families into which the proposals were sorted. -/
inductive Family
  | «factoring-based» | «discrete-log/pairing/class group» | «integer/Mersenne/approx-GCD» | «knapsack/subset sum»
  | «plain LWE/SIS» | «ring/module LWE» | NTRU | «GGH-type lattice trapdoor» | «lattice isomorphism»
  | «knowledge/evasive/hint lattice assumptions» | «multilinear maps/obfuscation»
  | «plain or QC Hamming decoding/LPN» | «algebraic-code McEliece» | «LDPC/MDPC/sparse-key codes» | «rank metric»
  | «code signatures (Schnorr-Lyubashevsky, KKS, UUV)» | «code/tensor/polynomial isomorphism»
  | «oil and vinegar» | «big-field multivariate (HFE, C*)» | «other multivariate»
  | «SIDH-type isogeny» | «SQIsign-type isogeny» | «class-group-action isogeny»
  | «braid/conjugacy groups» | «matrix/semidirect/other non-commutative» | «tropical/semiring»
  | «MPC/VOLE-in-the-head on a one-way function» | «local PRG» | other
  deriving DecidableEq

/-- The record of one design. -/
structure Design where
  /-- The number of its line in the two files. -/
  line : Nat
  /-- `id`: for a proposal, its ePrint number. -/
  id : String
  /-- `sample` -/
  sample : Sample
  /-- `year`: when it was submitted or proposed. -/
  year : Nat
  /-- `name` -/
  name : String
  /-- `grade`. The counts work the grade out from the two reports, and a test compares it with this. -/
  listedGrade : Nat
  /-- `outcome` -/
  outcome : Outcome
  /-- `attack` -/
  attack : List Attack
  /-- `attack_year`: the year of the first attack that reached the outcome. -/
  attackYear : Option Nat
  /-- `flaw`: whether a repairable flaw was found in the protocol. -/
  flaw : Bool
  /-- `remark`: whether the entry has a note on a close call. -/
  remark : Bool
  /-- `analyzed`: whether an analysis by anyone but its authors was found. -/
  analyzed : Bool
  /-- `family`: for proposals only. -/
  family : Option Family
  /-- The columns of `grades.csv` that end in `_1`. -/
  first : Report
  /-- The columns of `grades.csv` that end in `_2`. -/
  second : Report
  deriving DecidableEq

end BrokenDesigns
