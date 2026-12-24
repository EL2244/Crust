import Mathlib

/-!
# The schedule (Section 4.4)

There are `n + 1` blocks, and the loop has one phase for each, in which the locks of that block are opened. In phase `φ`
the blocks stand in the order `φ, φ + 1, …, φ + n`. A phase has `m + 1` rounds, each of which evaluates one copy. A round
is a sweep to the left, which visits the blocks in order, followed by a sweep to the right, which visits them in the
reverse order.

The paper spends separate sweeps on (Projection), on initializing the control state, and on (Rotation). Here the last
sweep of a phase does the rotation, and the other two are not needed.
-/

namespace VariableDensity.Stacks

/-- A sweep to the left moves the times from the right stack onto the left stack, and a sweep to the right moves them
back. -/
inductive Sweep
  | left
  | right
  deriving DecidableEq

instance : Fintype Sweep := ⟨{.left, .right}, by rintro (_ | _) <;> simp⟩

/-- A time of the loop. -/
structure Time (n m : ℕ) where
  phase : Fin (n + 1)
  round : Fin (m + 1)
  sweep : Sweep
  /-- Where the visited block stands in the order of this phase. -/
  place : Fin (n + 1)
  deriving DecidableEq, Fintype

variable {n m : ℕ}

@[simp] theorem succ_sub_one (i : Fin n) : i.succ - 1 = i.castSucc := by rw [← Fin.coeSucc_eq_succ, add_sub_cancel_right]

namespace Time

/-- The paper's `T`. -/
theorem card : Fintype.card (Time n m) = 2 * (n + 1) ^ 2 * (m + 1) := by
  simp [← Fintype.card_congr (proxy_equiv% (Time n m)), show Fintype.card Sweep = 2 from rfl]
  ring

/-- The block that a time visits. -/
def block (t : Time n m) : Fin (n + 1) := t.phase + t.place

/-! ## The loop -/

/-- The time `t + 1`. -/
def next : Time n m → Time n m
  | ⟨φ, ρ, .left, i⟩ => if i ≠ .last n then ⟨φ, ρ, .left, i + 1⟩ else ⟨φ, ρ, .right, i⟩
  | ⟨φ, ρ, .right, i⟩ =>
    if i ≠ 0 then ⟨φ, ρ, .right, i - 1⟩ else if ρ ≠ .last m then ⟨φ, ρ + 1, .left, 0⟩ else ⟨φ + 1, 0, .left, 0⟩

/-- `t` is the last time of its phase. It visits the block whose locks the phase has opened. -/
abbrev EndsPhase (t : Time n m) : Prop := t.round = .last m ∧ t.sweep = .right ∧ t.place = 0

/-- The last time of the last phase. -/
def last : Time n m := ⟨.last n, .last m, .right, 0⟩

/-- There are five kinds of steps. -/
@[elab_as_elim] theorem kinds {motive : Time n m → Prop}
    (leftwards : ∀ φ ρ (i : Fin n), motive ⟨φ, ρ, .left, i.castSucc⟩)
    (turn : ∀ φ ρ, motive ⟨φ, ρ, .left, .last n⟩)
    (rightwards : ∀ φ ρ (i : Fin n), motive ⟨φ, ρ, .right, i.succ⟩)
    (endOfRound : ∀ φ (ρ : Fin m), motive ⟨φ, ρ.castSucc, .right, 0⟩)
    (endOfPhase : ∀ φ, motive ⟨φ, .last m, .right, 0⟩) (t : Time n m) : motive t :=
  match t with
  | ⟨φ, ρ, .left, i⟩ => Fin.lastCases (turn φ ρ) (leftwards φ ρ) i
  | ⟨φ, ρ, .right, i⟩ => Fin.cases (Fin.lastCases (endOfPhase φ) (endOfRound φ) ρ) (rightwards φ ρ) i

theorem next_bijective : Function.Bijective (next : Time n m → Time n m) := by
  refine Finite.injective_iff_bijective.1 fun t t' => ?_
  cases t using kinds <;> cases t' using kinds <;> simp [next, eq_comm]

/-- The number of steps since the start of the first phase. -/
def number (t : Time n m) : ℕ :=
  (t.phase * (m + 1) + t.round) * (2 * n + 2) + if t.sweep = .left then t.place.val else 2 * n + 1 - t.place

theorem number_next {t : Time n m} (h : t ≠ last) : t.next.number = t.number + 1 := by
  cases t using kinds with
  | endOfPhase φ =>
    cases φ using Fin.lastCases with
    | last => exact absurd rfl h
    | cast φ => simp [next, number]; grind
  | _ => simp [next, number] <;> grind

/-! ## The chains -/

/-- The next time that visits the same block. This is the paper's `t'`. In the next phase, every block is one place
further up. -/
def revisit : Time n m → Time n m
  | ⟨φ, ρ, .left, i⟩ => ⟨φ, ρ, .right, i⟩
  | ⟨φ, ρ, .right, i⟩ => if ρ ≠ .last m then ⟨φ, ρ + 1, .left, i⟩ else ⟨φ + 1, 0, .left, i - 1⟩

theorem block_revisit (t : Time n m) : t.revisit.block = t.block := by
  obtain ⟨φ, ρ, _ | _, i⟩ := t
  · rfl
  · by_cases h : ρ = .last m <;> simp [revisit, block, h]

/-- The time `t₀` whose keys come out of the locks of the block `B`. It is the first visit to `B` after the phase of `B`. -/
def locked (B : Fin (n + 1)) : Time n m := ⟨B + 1, 0, .left, .last n⟩

@[simp] theorem block_locked (B : Fin (n + 1)) : (locked B : Time n m).block = B := by
  simp only [locked, block]
  rw [add_right_comm, add_assoc, Fin.last_add_one, add_zero]

/-- The number of visits to the block of `t` since its time `t₀`. -/
def visits (t : Time n m) : ℕ := ((n - t.place) * (m + 1) + t.round) * 2 + if t.sweep = .left then 0 else 1

theorem visits_revisit {t : Time n m} (h : ¬t.EndsPhase) : t.revisit.visits = t.visits + 1 := by
  cases t using kinds with
  | endOfPhase φ => exact absurd ⟨rfl, rfl, rfl⟩ h
  | rightwards φ ρ i =>
    have further : n - i = n - (i + 1) + 1 := by omega
    cases ρ using Fin.lastCases <;> simp [revisit, visits, further] <;> ring
  | _ => simp [revisit, visits] <;> ring

end Time

/-! ## The times on the two stacks -/

/-- The places before `i`, nearest first. -/
def before (i : Fin (n + 1)) : List (Fin (n + 1)) := ((List.finRange (n + 1)).take i).reverse

/-- The places after `i`, nearest first. -/
def after (i : Fin (n + 1)) : List (Fin (n + 1)) := (List.finRange (n + 1)).drop (i + 1)

@[simp] theorem before_zero : before (0 : Fin (n + 1)) = [] := by simp [before]

@[simp] theorem before_succ (i : Fin n) : before i.succ = i.castSucc :: before i.castSucc := by
  rw [before, Fin.val_succ, List.take_succ_eq_append_getElem (by simp), List.reverse_append, List.getElem_finRange]
  rfl

theorem last_cons_before : .last n :: before (.last n) = (List.finRange (n + 1)).reverse := by
  simp [before, List.finRange_succ_last]

@[simp] theorem after_last : after (.last n) = [] := by simp [after]

@[simp] theorem after_castSucc (i : Fin n) : after i.castSucc = i.succ :: after i.succ := by
  rw [after, List.drop_eq_getElem_cons (by simp), List.getElem_finRange]
  rfl

theorem zero_cons_after : 0 :: after 0 = List.finRange (n + 1) := by simp [after, List.finRange_succ]

theorem ne_of_mem_before {i j : Fin (n + 1)} (h : j ∈ before i) : j ≠ i := by
  obtain ⟨k, lt, rfl⟩ := List.mem_take_iff_getElem.1 (List.mem_reverse.1 h)
  exact Fin.ne_of_val_ne (by simp; omega)

theorem ne_of_mem_after {i j : Fin (n + 1)} (h : j ∈ after i) : j ≠ i := by
  obtain ⟨k, lt, rfl⟩ := List.mem_drop_iff_getElem.1 h
  exact Fin.ne_of_val_ne (by simp; omega)

namespace Time

/-- The times that lie under `t` on its stack, from the top. They are the rest of the present sweep. -/
def below : Time n m → List (Time n m)
  | ⟨φ, ρ, .left, i⟩ => (after i).map fun j => ⟨φ, ρ, .left, j⟩
  | ⟨φ, ρ, .right, i⟩ => (before i).map fun j => ⟨φ, ρ, .right, j⟩

/-- The times on the other stack, from the top. They are the next visits to the blocks that the present sweep has passed. -/
def opposite : Time n m → List (Time n m)
  | ⟨φ, ρ, .left, i⟩ => (before i).map fun j => revisit ⟨φ, ρ, .left, j⟩
  | ⟨φ, ρ, .right, i⟩ => (after i).map fun j => revisit ⟨φ, ρ, .right, j⟩

/-- Once `t` has been removed, neither stack holds a time for its block. -/
theorem block_ne {t t' : Time n m} (h : t' ∈ t.below ∨ t' ∈ t.opposite) : t'.block ≠ t.block := by
  obtain ⟨j, elsewhere, block⟩ : ∃ j, (j ∈ before t.place ∨ j ∈ after t.place) ∧ t'.block = t.phase + j := by
    obtain ⟨φ, ρ, _ | _, i⟩ := t <;> obtain ⟨j, mem, rfl⟩ | ⟨j, mem, rfl⟩ := h.imp List.mem_map.1 List.mem_map.1
    exacts [⟨j, .inr mem, rfl⟩, ⟨j, .inl mem, rfl⟩, ⟨j, .inl mem, rfl⟩, ⟨j, .inr mem, block_revisit _⟩]
  exact fun same => elsewhere.elim ne_of_mem_before ne_of_mem_after (add_left_cancel (block.symm.trans same))

/-- (Rotation.) The next phase starts with the times that the last sweep has put on the right stack, and with `t₀` beneath
them. -/
theorem rotation {t : Time n m} (h : t.EndsPhase) : t.next :: t.next.below = t.opposite ++ [locked t.phase] := by
  obtain ⟨φ, ρ, sweep, i⟩ := t
  obtain ⟨rfl, rfl, rfl⟩ : ρ = .last m ∧ sweep = .right ∧ i = 0 := h
  calc _ = (0 :: after 0).map fun j => (⟨φ + 1, 0, .left, j⟩ : Time n m) := by simp [next, below]
    _ = _ := by
      rw [zero_cons_after, List.finRange_succ_last]
      simp [opposite, revisit, locked, after, List.finRange_succ]

end Time
end VariableDensity.Stacks
