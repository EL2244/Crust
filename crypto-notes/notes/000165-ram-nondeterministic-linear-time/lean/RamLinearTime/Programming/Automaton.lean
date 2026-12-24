import RamLinearTime.Programming.ConstTime

/-!
# A random-access machine, reduced to what the proof uses

All that matters about a word RAM is that its state is a few words, and that a step accesses one cell and takes constant time.
-/

namespace RamLinearTime

/-- A machine whose state is one number. In step `i` and state `s` it accesses the cell `address i s`. If it finds `v` there, it leaves
`store i s v` and goes to the state `next i s v`. The state and the memory start at zero. -/
structure Automaton where
  address : (i s : ℕ) → ℕ
  store : (i s v : ℕ) → ℕ
  next : (i s v : ℕ) → ℕ

namespace Automaton

variable (A : Automaton)

/-- The state and the memory after `i` steps. -/
def run : ℕ → ℕ × (ℕ → ℕ)
  | 0 => (0, fun _ => 0)
  | i + 1 =>
    let c := run i
    let α := A.address i c.1
    (A.next i c.1 (c.2 α), Function.update c.2 α (A.store i c.1 (c.2 α)))

/-- The state before step `i`. -/
def state (i : ℕ) : ℕ := (A.run i).1
/-- The memory before step `i`. -/
def memory (i : ℕ) : ℕ → ℕ := (A.run i).2
/-- The cell that step `i` accesses. -/
def cell (i : ℕ) : ℕ := A.address i (A.state i)
/-- What step `i` finds in its cell. -/
def found (i : ℕ) : ℕ := A.memory i (A.cell i)
/-- What step `i` leaves in its cell. -/
def left (i : ℕ) : ℕ := A.store i (A.state i) (A.found i)

@[simp] theorem state_zero : A.state 0 = 0 := rfl
@[simp] theorem memory_zero (α : ℕ) : A.memory 0 α = 0 := rfl
theorem state_succ (i : ℕ) : A.state (i + 1) = A.next i (A.state i) (A.found i) := rfl
theorem memory_succ (i : ℕ) : A.memory (i + 1) = Function.update (A.memory i) (A.cell i) (A.left i) := rfl

/-- A cell keeps its content while it is not accessed. -/
theorem memory_eq_of_unaccessed {i j α : ℕ} (le : i ≤ j) (h : ∀ k, i ≤ k → k < j → A.cell k ≠ α) : A.memory j α = A.memory i α := by
  induction j, le using Nat.le_induction with
  | base => rfl
  | succ j le ih =>
    rw [memory_succ, Function.update_of_ne (h j le j.lt_succ_self).symm, ih fun k le lt => h k le (by omega)]

/-- A cell holds what the last access left there. -/
theorem memory_eq_left {i j : ℕ} (lt : i < j) (h : ∀ k, i < k → k < j → A.cell k ≠ A.cell i) : A.memory j (A.cell i) = A.left i := by
  rw [A.memory_eq_of_unaccessed (i := i + 1) lt h, memory_succ, Function.update_self]

/-- All addresses, contents and states are less than `N`. -/
structure Below (N : ℕ) : Prop where
  address : ∀ i s, A.address i s < N
  store : ∀ i s v, A.store i s v < N
  next : ∀ i s v, A.next i s v < N

variable {A} {N N' : ℕ}

theorem Below.pos (h : A.Below N) : 0 < N := Nat.zero_lt_of_lt (h.address 0 0)

theorem Below.mono (h : A.Below N) (le : N ≤ N') : A.Below N' :=
  ⟨fun _ _ => (h.address ..).trans_le le, fun _ _ _ => (h.store ..).trans_le le, fun _ _ _ => (h.next ..).trans_le le⟩

theorem Below.state (h : A.Below N) : ∀ i, A.state i < N
  | 0 => h.pos
  | _ + 1 => h.next ..

theorem Below.memory (h : A.Below N) (i α : ℕ) : A.memory i α < N := by
  induction i with
  | zero => exact h.pos
  | succ i ih => rw [memory_succ, Function.update_apply]; split; exacts [h.store .., ih]

end Automaton

/-- A step of the automaton `A a` takes constant time. -/
structure ConstTime.Steps {α : Type} (C : ConstTime α) (A : α → Automaton) : Prop where
  address : ∀ ⦃i s : α → ℕ⦄, C.Num i → C.Num s → C.Num fun a => (A a).address (i a) (s a)
  store : ∀ ⦃i s v : α → ℕ⦄, C.Num i → C.Num s → C.Num v → C.Num fun a => (A a).store (i a) (s a) (v a)
  next : ∀ ⦃i s v : α → ℕ⦄, C.Num i → C.Num s → C.Num v → C.Num fun a => (A a).next (i a) (s a) (v a)

attribute [const_time_rule] ConstTime.Steps.address ConstTime.Steps.store ConstTime.Steps.next

/-- A step of the automaton `A z` takes constant time, given random access to the list `z`. -/
def Uniform (A : List ℕ → Automaton) : Prop :=
  ∀ ⦃α : Type⦄ ⦃C : ConstTime α⦄ ⦃z : α → List ℕ⦄, C.List z → C.Steps fun a => A (z a)

end RamLinearTime
