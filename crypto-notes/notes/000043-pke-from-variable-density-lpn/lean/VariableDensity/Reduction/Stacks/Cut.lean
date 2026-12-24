import VariableDensity.Reduction.Stacks.Step

/-!
# Every loop of pads passes the cut (Sections 2.5 and 4.7)

Follow a path for as long as it contributes pads. Every key that is in transit at the last time is used in the first
sweep. So if the path carries a string of such a key, then it contributes a term within that sweep, and ends there. Hence
a path can go round the loop only through a node of the last time that carries nothing. These nodes are the cut.
-/

noncomputable section
namespace VariableDensity.Stacks
open Complexity Cryptography Function

variable {Guess Copy Counter : Type} {n m w l : ℕ}

/-- The cut consists of the nodes of the last time that carry no part of any key. -/
def Cut (v : Node (Time n m) (State Guess Counter n w l) l) : Prop :=
  v.time = .last ∧ v.state.control.name = none ∧ ∀ B ≠ v.time.block, v.state.names B = none

/-- A node of the first sweep that still carries a string from the previous turn of the loop. In the first phase, the
block `B` stands at the place `B`. -/
def Late (v : Node (Time n m) (State Guess Counter n w l) l) : Prop :=
  ∃ i B, v.time = ⟨0, 0, .left, i⟩ ∧ i < B ∧ v.state.names B ≠ none

open Classical in
/-- The loop is unrolled: it starts at the cut, and the late nodes come after the last time. -/
def rank (v : Node (Time n m) (State Guess Counter n w l) l) : ℕ :=
  if Cut v then 0 else 1 + v.time.number + if Late v then (Time.last : Time n m).number + 1 else 0

/-- A path that contributes a pad in the first sweep, and has a name for a key that this sweep has yet to use, is late. -/
theorem late_of_arrive {i B : Fin (n + 1)} {σ : Control Guess Counter w l} {names : Fin (n + 1) → Name w l} {α β : Str l}
    {v : Node (Time n m) (State Guess Counter n w l) l} (pad : arrive ⟨0, 0, .left, i⟩ σ names α β = (v, none))
    (ahead : i ≤ B) (carries : names B ≠ none) : Late v := by
  obtain ⟨rfl, name⟩ := Prod.mk.inj pad
  rw [Time.block, zero_add] at name
  have other : B ≠ i := fun same => carries (same ▸ name)
  exact ⟨i, B, rfl, lt_of_le_of_ne ahead other.symm, by simpa [Time.block, other] using carries⟩

variable [Zero Guess] {M : Reader Copy Counter (Str l) (m + 1)} {κ : Keys (Time n m) Guess w l} {b : F2}
  {v v' : Node (Time n m) (State Guess Counter n w l) l} {y : Guess} {q : Name w l}

theorem time_step : (step M κ b v y q).1.time = v.time.next := by
  simp only [step]
  split_ifs <;> rfl

/-- A path that passes the last time outside the cut becomes late. -/
theorem late_of_last (pad : step M κ b v y q = (v', none)) (last : v.time = .last) (uncut : ¬Cut v) : Late v' := by
  obtain ⟨B, carries⟩ : ∃ B, update v.state.names v.time.block v.state.control.name B ≠ none := by
    by_contra! nothing
    exact uncut ⟨last, by simpa using nothing v.time.block, fun B other => by simpa [other] using nothing B⟩
  refine late_of_arrive (σ := { v.state.control with name := q }) (α := v.state.other) (β := v.index) ?_
    (Fin.zero_le B) carries
  simpa [step, execute, last, Time.last, Time.next, Time.EndsPhase] using pad

/-- A late path stays late for as long as it contributes pads. -/
theorem late_of_late (pad : step M κ b v y q = (v', none)) (late : Late v) : Late v' := by
  obtain ⟨i, B, time, ahead, carries⟩ := late
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (ahead.trans_le B.le_last).ne
  simp only [step, time, Time.next, Time.EndsPhase, ne_eq, Fin.castSucc_ne_last, not_false_eq_true, ite_true, reduceCtorEq,
    false_and, and_false, ite_false, Fin.coeSucc_eq_succ] at pad
  exact late_of_arrive pad (Fin.castSucc_lt_iff_succ_le.1 ahead) (by simpa [Time.block, ahead.ne'] using carries)

/-- **Outside the cut, a path that contributes a pad moves forward.** -/
theorem rank_lt (pad : step M κ b v y q = (v', none)) (uncut' : ¬Cut v') : rank v < rank v' := by
  have time : v'.time = v.time.next := (congrArg (·.1.time) pad).symm.trans time_step
  by_cases last : v.time = .last
  · have early : ¬Late v := by simp [Late, last, Time.last]
    grind [rank, late_of_last pad last]
  · grind [rank, late_of_late pad, Time.number_next last]

end VariableDensity.Stacks
