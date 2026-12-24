import ThresholdCircuits.Tower.Reads

/-!
# Pointer machines

A pointer machine is at one of many nodes and in one of few states. In a step it guesses its next state. The two states
determine a name, which the node resolves to a cell; a weight, which depends on the content of this cell; and a move to
the next node. No table is indexed by both a node and a state, so the machine has a short description.

The main lemma builds a machine that runs a sequence of calls to branching programs.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

/-- A pointer machine whose cells hold elements of `A`. Its input has the cells `I` at each of the sources `Src`. -/
structure Machine (Src I A Name Block Offset Node State Move : Type) where
  (start halt : Node × State)
  next : Node → Move → Node
  source : Node → Name → Src
  block : Node → Name → Block
  move : State → State → Move
  cell : State → State → Name × (I ⊕ Offset)
  weight : State → State → A → ℤ
  abs_weight : ∀ s s' a, |weight s s' a| ≤ 1

variable {Src I A Name Block Offset Node State Move : Type}

/-- The content of a cell, when the input is `y` and the work memory is `z`. -/
def resolve (y : Src → I → A) (z : Block × Offset → A) (source : Name → Src) (block : Name → Block)
    (cell : Name × (I ⊕ Offset)) : A :=
  cell.2.elim (y (source cell.1)) fun o => z (block cell.1, o)

open Classical in
/-- The total weight of the runs that halt after exactly `t` steps. -/
def Machine.run [Fintype State] (m : Machine Src I A Name Block Offset Node State Move) (y : Src → I → A)
    (z : Block × Offset → A) : ℕ → Node → State → ℤ
  | 0, g, s => if (g, s) = m.halt then 1 else 0
  | t + 1, g, s => ∑ s', m.weight s s' (resolve y z (m.source g) (m.block g) (m.cell s s')) *
      m.run y z t (m.next g (m.move s s')) s'

/-- For each branch, a sequence of calls. A call sums over the branching programs of one kind. -/
structure Calls (Src I A Name Block Offset Branch Kind Prog Q : Type) (calls S : ℕ) where
  wanted : Branch → Fin calls → Kind
  source : Branch → Fin calls → Name → Src
  block : Branch → Fin calls → Name → Block
  kind : Prog → Kind
  steps : Prog → Fin (S + 1)
  first : Prog → Q
  cell : Prog → ℕ → Q → Q → Name × (I ⊕ Offset)
  weight : Prog → ℕ → Q → Q → A → ℤ
  abs_weight : ∀ p t q q' a, |weight p t q q' a| ≤ 1

namespace Calls

variable {Branch Kind Prog Q : Type} {calls S : ℕ} (c : Calls Src I A Name Block Offset Branch Kind Prog Q calls S)

/-- A node is a dead end, or the end of all calls, or a call. -/
abbrev Nodes (Branch : Type) (calls : ℕ) : Type := Option (Option (Branch × Fin calls))

/-- The moves are: stay, wait at the end, go to the next call, take a branch, and insist that the call has a given
kind. -/
abbrev Moves (Branch Kind : Type) : Type := Option Bool ⊕ Branch ⊕ Kind

/-- The states are: at the start, between two calls, about to take a branch, and inside a program with some steps to
go. -/
abbrev States (Branch Prog Q : Type) (S : ℕ) : Type := Bool ⊕ Branch ⊕ Prog × Fin (S + 1) × Q

/-- The node at which `k` calls are left. -/
def node (b : Branch) : ℕ → Nodes Branch calls
  | 0 => some none
  | k + 1 => if h : k < calls then some (some (b, ⟨k, h⟩)) else none

open Classical in
/-- The effect of a move. -/
def next : Nodes Branch calls → Moves Branch Kind → Nodes Branch calls
  | g, .inl none => g
  | some none, .inl (some false) => some none
  | some (some (b, i)), .inl (some true) => node b i
  | some none, .inr (.inl b) => node b calls
  | some (some (b, i)), .inr (.inr k) => if k = c.wanted b i then some (some (b, i)) else none
  | _, _ => none

/-- The move that goes with a change of state. -/
def move : States Branch Prog Q S → States Branch Prog Q S → Moves Branch Kind
  | .inr (.inl b), _ => .inr (.inl b)
  | .inl true, .inl true => .inl (some false)
  | .inl true, .inr (.inr (p, _)) => .inr (.inr (c.kind p))
  | .inr (.inr _), .inl true => .inl (some true)
  | _, _ => .inl none

open Classical in
/-- The weight of a change of state. -/
def edge (a : A) : States Branch Prog Q S → States Branch Prog Q S → ℤ
  | .inl false, .inr (.inl _) | .inr (.inl _), .inl true | .inl true, .inl true => 1
  | .inl true, .inr (.inr (p, t, q)) => if q = c.first p then if t = c.steps p then 1 else 0 else 0
  | .inr (.inr (_, t, _)), .inl true => if t = 0 then 1 else 0
  | .inr (.inr (p, t, q)), .inr (.inr (p', t', q')) =>
    if p' = p then if t'.1 + 1 = t then c.weight p t' q q' a else 0 else 0
  | _, _ => 0

variable [Inhabited Src] [Inhabited Block] [Inhabited Name] [Inhabited Offset]

/-- The machine that makes the calls. -/
def machine : Machine Src I A Name Block Offset (Nodes Branch calls) (States Branch Prog Q S) (Moves Branch Kind) where
  start := (some none, .inl false)
  halt := (some none, .inl true)
  next := c.next
  source | some (some (b, i)) => c.source b i | _ => default
  block | some (some (b, i)) => c.block b i | _ => default
  move := c.move
  cell | .inr (.inr (p, _, q)), .inr (.inr (_, t, q')) => c.cell p t q q' | _, _ => (default, .inr default)
  weight s s' a := c.edge a s s'
  abs_weight s s' a := by
    unfold edge
    repeat' split
    all_goals first | exact c.abs_weight _ _ _ _ _ | simp

variable [Fintype Branch] [Fintype Prog] [Fintype Q] (y : Src → I → A) (z : Block × Offset → A)

/-- No run leaves the dead end. -/
theorem run_dead (t : ℕ) (s) : c.machine.run y z t none s = 0 := by
  have (m : Moves Branch Kind) : c.machine.next none m = none := by rcases m with (_ | _ | _) | _ | _ <;> rfl
  induction t generalizing s with
  | zero => simp [Machine.run, machine]
  | succ t ih => simp [Machine.run, this, ih]

theorem run_zero (g s) :
    c.machine.run y z 0 g s = open Classical in if g = some none ∧ s = .inl true then 1 else 0 := by
  rw [Machine.run]
  split_ifs <;> simp_all [machine]

theorem run_succ (t : ℕ) (g s) : c.machine.run y z (t + 1) g s =
    ∑ s', c.edge (resolve y z (c.machine.source g) (c.machine.block g) (c.machine.cell s s')) s s' *
      c.machine.run y z t (c.next g (c.move s s')) s' := rfl

variable (φ : Branch → Fin calls → Prog → ℕ → Q → ℤ) (zero : ∀ b i p q, φ b i p 0 q = 1)
  (step : ∀ b i p, ∀ t < (c.steps p).1, ∀ q, φ b i p (t + 1) q =
    ∑ q', c.weight p t q q' (resolve y z (c.source b i) (c.block b i) (c.cell p t q q')) * φ b i p t q')
include zero step

/-- Inside a branching program with `t` steps to go, the machine computes its value `φ` and moves on to the next
call. -/
theorem run_inside (b : Branch) (i : Fin calls) (p : Prog) (time : ℕ) (t : Fin (S + 1)) (le : t ≤ c.steps p) (q : Q) :
    c.machine.run y z time (some (some (b, i))) (.inr (.inr (p, t, q))) =
      if t.1 + 1 ≤ time then φ b i p t q * c.machine.run y z (time - (t + 1)) (node b i) (.inl true) else 0 := by
  classical
  induction time generalizing t q with
  | zero => simp [run_zero]
  | succ time ih =>
    rw [run_succ]
    cases t using Fin.cases with
    | zero => simp [edge, move, next, zero]
    | succ t =>
      have lt : t.1 < c.steps p := le
      have same (t' : Fin (S + 1)) : t'.1 = t ↔ t' = t.castSucc := by rw [Fin.ext_iff]; rfl
      have below : t.castSucc ≤ c.steps p := lt.le
      simp [edge, move, next, Fintype.sum_prod_type, same, ih _ below, step b i p t lt, sum_mul, mul_assoc]
      rfl

open Classical in
/-- Between two calls, the machine sums over the choices of programs for the `k` calls that are left. -/
theorem run_between (b : Branch) (k : ℕ) (hk : k ≤ calls) (time : ℕ) :
    c.machine.run y z time (node b k) (.inl true) = ∑ p : Fin k → Prog,
      if ∑ i, ((c.steps (p i)).1 + 2) ≤ time then
        ∏ i, if c.kind (p i) = c.wanted b (i.castLE hk) then
          φ b (i.castLE hk) (p i) (c.steps (p i)) (c.first (p i)) else 0
      else 0 := by
  induction k generalizing time with
  | zero =>
    suffices c.machine.run y z time (some none) (.inl true) = 1 by simpa [node]
    induction time with
    | zero => simp [run_zero]
    | succ time ih => simp [run_succ, edge, move, next, ih, run_dead]
  | succ k ih =>
    rw [node, dite_eq_left (show k < calls from hk)]
    cases time with
    | zero => simp [run_zero]
    | succ time =>
      calc _ = ∑ p, c.machine.run y z time (if c.kind p = c.wanted b ⟨k, hk⟩ then some (some (b, ⟨k, hk⟩)) else none)
            (.inr (.inr (p, c.steps p, c.first p))) := by
            simp [run_succ, edge, move, next, run_dead, Fintype.sum_prod_type]
        _ = _ := ?_
      rw [← (Fin.snocEquiv fun _ => Prog).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun p _ => ?_
      have e (ps : Fin k → Prog) : (Fin.snocEquiv fun _ => Prog) (p, ps) = Fin.snoc (α := fun _ => Prog) ps p := rfl
      have last : (Fin.last k).castLE hk = ⟨k, hk⟩ := rfl
      simp only [e, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, last]
      by_cases right : c.kind p = c.wanted b ⟨k, hk⟩
      · simp only [ite_eq_left right]
        rw [c.run_inside y z φ zero step _ _ _ _ _ le_rfl]
        split_ifs with enough
        · rw [ih (by omega), mul_sum]
          exact sum_congr rfl fun ps _ => by rw [mul_ite, mul_zero]; exact if_congr (by omega) (mul_comm _ _) rfl
        · exact (sum_eq_zero fun ps _ => ite_eq_right (by omega)).symm
      · simp [right, run_dead]

open Classical in
/-- **The machine makes the calls.** It sums over the branches and over the choices of programs that fit into the
time. -/
theorem run_machine (time : ℕ) : c.machine.run y z (time + 2) c.machine.start.1 c.machine.start.2 =
    ∑ b, ∑ p : Fin calls → Prog, if ∑ i, ((c.steps (p i)).1 + 2) ≤ time then
      ∏ i, if c.kind (p i) = c.wanted b i then φ b i (p i) (c.steps (p i)) (c.first (p i)) else 0 else 0 := by
  refine Eq.trans ?_ (sum_congr rfl fun b _ => c.run_between y z φ zero step b calls le_rfl time)
  change c.machine.run y z (time + 1 + 1) (some none) (.inl false) = _
  have (b : Branch) : c.machine.run y z (time + 1) (some none) (.inr (.inl b)) =
      c.machine.run y z time (node b calls) (.inl true) := by simp [run_succ, edge, move, next]
  rw [run_succ]
  simp [edge, move, next, this]

end Calls

end ThresholdCircuits
