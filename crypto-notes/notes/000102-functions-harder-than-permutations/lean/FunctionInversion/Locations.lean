import FunctionInversion.Admissible

/-!
# Locations, trials and rounds

A location names a segment of a run without knowing the function. The points are selected in rounds, each of which makes
`k` trials in one segment. This file has the vocabulary that the selection process and the verifier share.
-/

noncomputable section
namespace FunctionInversion
open Finset

variable [Parameters] [Setting]

/-- **Definition 6.1.** The location `(y, i)` stands for the `i`-th segment of the run of `y`. Runs are padded to `2 I`
segments, so that for half of the locations the history is the whole run. -/
abbrev Location := Y × Fin (2 * I)

/-- The points queried before the segment. -/
def history (e : Location) (f : U → Y) : Finset U := (tree e.1).first (e.2 * t) f

/-- The points queried in the history and in the segment. -/
def throughSegment (e : Location) (f : U → Y) : Finset U := (tree e.1).first (e.2 * t + t) f

/-- The point that step `s` of the segment queries, unless it is a dummy step. -/
def pointAt (e : Location) (s : Fin t) (f : U → Y) : Option U := (tree e.1).query (e.2 * t + s) f

theorem history_adaptive (e : Location) : Adaptive (history e) := (tree _).adaptive _
theorem throughSegment_adaptive (e : Location) : Adaptive (throughSegment e) := (tree _).adaptive _

theorem history_subset (e : Location) (f : U → Y) : history e f ⊆ throughSegment e f :=
  (tree _).first_mono (Nat.le_add_right _ _) f

/-- A point of the segment is not in the history. -/
theorem mem_segment_of_pointAt {e : Location} {s : Fin t} {f : U → Y} {x : U} (h : pointAt e s f = some x) :
    x ∈ throughSegment e f ∧ x ∉ history e f :=
  ⟨(tree _).mem_first.2 ⟨_, Nat.add_lt_add_left s.2 _, h⟩,
    fun old => ((tree _).query_eq_some.1 h).2 ((tree _).first_mono (Nat.le_add_right _ _) f old)⟩

theorem pointAt_determined (e : Location) (s : Fin t) : DeterminedBy (throughSegment e) (pointAt e s) :=
  ((tree _).query_determined _).mono ((tree _).first_mono (Nat.add_le_add_left s.2.le _))

/-- What the verifier is told about a trial. -/
structure Trial where
  /-- A step of the round's segment. This is a public coin. -/
  step : Fin t
  /-- The entry of the witness: the length of the truncated run, or 0 if the trial selects no point. -/
  entry : ℕ

/-- What the verifier is told about a round. Lists of trials and of rounds have the latest first. -/
structure Round where
  /-- The location of the round. This is a public coin. -/
  location : Location
  trials : List Trial

/-- If the step of the trial queries `x`, then the trial *covers* the first `τ.entry` steps of the run for `x`. -/
def Trial.covered (e : Location) (f : U → Y) (τ : Trial) : Finset U :=
  match pointAt e τ.step f with
  | some x => (tree (f x)).first τ.entry f
  | none => ∅

/-- The point `v` is covered by some trial of the rounds `Z`. -/
def Covered (Z : List Round) (f : U → Y) (v : U) : Prop := ∃ R ∈ Z, ∃ τ ∈ R.trials, v ∈ τ.covered R.location f

end FunctionInversion
