import SixRounds.Birthday.Simulator
import SixRounds.Machines.Automaton

/-!
# The simulator without repeated searches

The simulator of `Birthday.Simulator` looks at all `O(m²)` chains in each of its moves. This one makes the same moves, but looks
at each chain only a constant number of times in the whole run, as in the paper's Lemma 19.4.

When a pair of entries appears, it creates a few *jobs* for the chain that starts with that pair. A job whose chain is too short
goes to sleep at the point where the chain stops, and is woken when that point is defined. A job that can never succeed is
dropped. The jobs that are awake are examined in the order of the list `chains`, so the first to succeed is the one that a
search would find.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical

variable (r : ℕ) (K Tag W X : Type)

/-- A member of the list `chains`, preceded by the places of its two entries in the table. -/
abbrev Candidate : Type := ℕ × ℕ × Bool × Vertex r K X

/-- A job watches a candidate, to see whether it is approaching or (if the bit is set) whether its check succeeds. The number is
the length, up to six, that the chain is to have by then. A check has a job for each way of splitting six between the two halves,
so that every job waits for one point at a time. -/
abbrev Job : Type := Bool × Candidate r K X × ℕ

/-- The jobs that are outstanding. The entries before the place `row` have woken their jobs and have been paired with each other,
and the entry at that place has been paired with those before `column`. -/
structure Agenda where
  awake : Finset (Job r K X) := ∅
  asleep : Finset (Point r Tag W × Job r K X) := ∅
  row : ℕ := 0
  column : ℕ := 0

/-- The state of the simulator. -/
structure Worker where
  memory : Memory r Tag W
  /-- The number of entries for which the table has room. -/
  capacity : ℕ
  agenda : Agenda r K Tag W X := {}
  /-- The query that is being answered. -/
  query : Option (Point r Tag W) := none
  /-- The number of moves that are left in its cascade. -/
  moves : ℕ := 0

variable {r K Tag W X} (net : Network r K Tag W X) (least : Finset (Job r K X) → Option (Job r K X))

abbrev Job.check (t : Job r K X) : Bool := t.1
abbrev Job.candidate (t : Job r K X) : Candidate r K X := t.2.1
abbrev Job.dir (t : Job r K X) : Bool := t.candidate.2.2.1
abbrev Job.origin (t : Job r K X) : Vertex r K X := t.candidate.2.2.2
abbrev Job.length (t : Job r K X) : ℕ := t.2.2

namespace Agenda
variable (T : List (Entry r Tag W)) (a : Agenda r K Tag W X)

/-- Add the jobs for the entries `e` and `e'`, whose places are `i` and `j`. -/
def enrol (i j : ℕ) (e e' : Entry r Tag W) (awake : Finset (Job r K X)) : Finset (Job r K X) :=
  awake ∪ Finset.univ.image fun p : Bool × Bool × Fin 7 => (p.1, (i, j, p.2.1, net.origin p.2.1 e e'), p.2.2.val)

/-- Give up a job. -/
def drop (t : Job r K X) : Agenda r K Tag W X := { a with awake := a.awake.erase t }

/-- Let a job sleep until the chain of `σ` grows in the direction `d`, if it still can. -/
def wait (t : Job r K X) (d : Bool) (σ : Vertex r K X) : Agenda r K Tag W X :=
  if 0 < ahead d (net.tip T d σ) then
    { a with awake := a.awake.erase t, asleep := insert (net.point d (net.tip T d σ), t) a.asleep }
  else a.drop t

/-- One step in taking note of a new entry `e`: wake a job that sleeps at its point, or pair it with one more entry. -/
def absorb (e : Entry r Tag W) : Agenda r K Tag W X :=
  match least (filedUnder a.asleep e.1) with
  | some t => { a with awake := insert t a.awake, asleep := a.asleep.erase (e.1, t) }
  | none =>
    match (net.both T)[a.column]? with
    | some e' => { a with awake := enrol net a.row a.column e e' (enrol net a.column a.row e' e a.awake), column := a.column + 1 }
    | none => { a with row := a.row + 1, column := 0 }

end Agenda

namespace Worker
variable (s : Worker r K Tag W X)

/-- Make a move of the cascade. -/
def play (M : Memory r Tag W) : Worker r K Tag W X := { s with memory := M, moves := s.moves - 1 }

/-- Change only the agenda. -/
def plan (a : Agenda r K Tag W X) : Worker r K Tag W X := { s with agenda := a }

/-- Examine a job. If it is a check, then `y` is the cipher's answer. -/
def examine (t : Job r K X) (y : X) : Worker r K Tag W X :=
  letI T := s.memory.1
  letI d := t.dir
  letI σ := t.origin
  letI τ := start r σ.2.1 (!d) y
  if net.reach T d σ < t.length then s.plan (s.agenda.wait net T t d σ)
  else if t.check then
    if net.IsCheck T d σ then
      if net.reach T (!d) τ < 6 - t.length then s.plan (s.agenda.wait net T t (!d) τ)
      else s.play (net.finish s.memory d (net.tip T d σ) (net.tip T (!d) τ))
    else s.plan (s.agenda.drop t)
  else if net.Approaching T d σ then s.play (draw s.memory (net.point d (net.tip T d σ)))
  else s.plan (s.agenda.drop t)

end Worker

/-- **The simulator as an automaton.** It takes note of the new entries first, and then examines the least job that is awake. -/
def Network.automaton : Automaton (Worker r K Tag W X) (Point r Tag W) W (K × Bool × X) X where
  receive s z :=
    letI M := if z ∈ net.points s.memory.1 then s.memory else draw s.memory z
    { s with memory := M, query := some z, moves := s.capacity - M.1.length }
  answer s := match s.query with
    | none => none
    | some z => if s.moves = 0 then some (net.answer s.memory.1 z) else none
  ask s := match (net.both s.memory.1)[s.agenda.row]? with
    | some _ => none
    | none => match least s.agenda.awake with
      | some t => if t.check ∧ net.IsCheck s.memory.1 t.dir t.origin then some (queryAt t.dir t.origin) else none
      | none => none
  step s y := match (net.both s.memory.1)[s.agenda.row]? with
    | some e => s.plan (s.agenda.absorb net least s.memory.1 e)
    | none => match least s.agenda.awake with
      | some t => s.examine net t (y.getD t.origin.2.2)
      | none => s.play s.memory

end SixRounds.Birthday
