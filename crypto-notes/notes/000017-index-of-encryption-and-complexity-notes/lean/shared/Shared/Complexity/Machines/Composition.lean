import Shared.Complexity.Machines.Basic

/-! One Turing machine after another, with an explicit bound on the time. The first machine prints onto an extra tape. That
tape is rewound, its left end is marked on a second extra tape, and it serves as the input of the second machine. -/

namespace Complexity.TuringMachine

variable (M N : TuringMachine)

namespace Composition

/-- One value for each tape: the buffer, the mark, the tapes of the first machine and those of the second. -/
def four {γ : Type} {m n : ℕ} (buffer mark : γ) (a : Fin m → γ) (b : Fin n → γ) : Fin (m + n + 1 + 1) → γ :=
  Fin.cons buffer (Fin.cons mark (Fin.append a b))

section
variable {γ : Type} {m n : ℕ} {u v : γ} {a : Fin m → γ} {b : Fin n → γ}

theorem four_buffer : four u v a b 0 = u := by simp only [four, Fin.cons_zero]
theorem four_mark : four u v a b (Fin.succ 0) = v := by simp only [four, Fin.cons_succ, Fin.cons_zero]
theorem four_first (k : Fin m) : four u v a b (k.castAdd n).succ.succ = a k := by simp only [four, Fin.cons_succ, Fin.append_left]
theorem four_second (k : Fin n) : four u v a b (k.natAdd m).succ.succ = b k := by simp only [four, Fin.cons_succ, Fin.append_right]

theorem eq_four {f : Fin (m + n + 1 + 1) → γ} (buffer : f 0 = u) (mark : f (Fin.succ 0) = v)
    (first : ∀ k : Fin m, f (k.castAdd n).succ.succ = a k) (second : ∀ k : Fin n, f (k.natAdd m).succ.succ = b k) :
    f = four u v a b :=
  funext <| Fin.cases buffer <| Fin.cases mark <|
    Fin.addCases (fun k => (first k).trans (four_first k).symm) fun k => (second k).trans (four_second k).symm

end

/-- The state for a state of the first machine. When that machine halts, the state 0 rewinds the buffer. -/
def firstState (q : Option (Fin M.states)) : Fin (M.states + N.states + 1) := q.elim 0 fun q => (q.castAdd _).succ

/-- The head of the buffer stays behind the last printed bit, and moves onto that bit when the first machine halts. -/
def printingMove (prints goesOn : Bool) : Move := if prints = goesOn then if prints then .right else .left else .stay

/-- As an input head, it does not move past the blank cell at either end. -/
def readingMove : (move : Move) → (cell mark : Option Bool) → Move
  | .left, _, mark => if mark = none then .left else .stay
  | .stay, _, _ => .stay
  | .right, cell, mark => if cell = none ∧ mark = none then .stay else .right

/-- The composed machine. -/
@[reducible] def machine : TuringMachine where
  states := M.states + N.states + 1
  tapes := M.tapes + N.tapes + 1 + 1
  start := firstState M N (some M.start)
  action q cell seen :=
    let first (k : Fin M.tapes) := seen (k.castAdd _).succ.succ
    let second (k : Fin N.tapes) := seen (k.natAdd _).succ.succ
    Fin.cons (α := fun _ => Action _ _)
      (if seen 0 = none then
        ⟨some (N.start.natAdd _).succ, .stay, four none (some true) first second,
          four .right .right (fun _ => .stay) fun _ => .stay, none⟩
      else ⟨some 0, .stay, seen, four .left .left (fun _ => .stay) fun _ => .stay, none⟩)
      (Fin.append
        (fun q =>
          let a := M.action q cell first
          let move := printingMove a.print.isSome a.next.isSome
          ⟨some (firstState M N a.next), a.inputMove, four a.print none a.write second, four move move a.move fun _ => .stay, none⟩)
        fun q =>
          let a := N.action q (seen 0) second
          let move := readingMove a.inputMove (seen 0) (seen (Fin.succ 0))
          ⟨a.next.map fun q => (q.natAdd _).succ, .stay, four (seen 0) (seen (Fin.succ 0)) first a.write,
            four move move (fun _ => .stay) a.move, a.print⟩) q

/-- The tape that holds `y` in the cells `0, …, y.length - 1`. -/
def buffer (y : List Bool) (i : ℤ) : Option Bool := if i < 0 then none else y[i.toNat]?

theorem buffer_eq_none {y : List Bool} {i : ℤ} : buffer y i = none ↔ i < 0 ∨ y.length ≤ i := by
  unfold buffer
  split_ifs <;> simp <;> omega

theorem buffer_pred (y : List Bool) (i : ℕ) : buffer y (i - 1) = inputCell y i := by
  cases i with
  | zero => rfl
  | succ i => rw [buffer, ite_eq_right (by omega), show (((i + 1 : ℕ) : ℤ) - 1).toNat = i by omega, inputCell]

theorem buffer_append (y : List Bool) (p : Option Bool) (i : ℤ) :
    buffer (y ++ p.toList) i = if i = y.length then p else buffer y i := by
  unfold buffer
  cases p <;> grind

variable {M N}

/-- The configuration while the first machine is in `c` and the extra heads are at `h`. -/
def first (N : TuringMachine) (c : M.Config) (h : ℤ) : (machine M N).Config :=
  ⟨some (firstState M N c.state), c.inputHead, four (buffer c.output) (fun _ => none) c.tape fun _ _ => none,
    four h h c.head fun _ => 0, []⟩

/-- The configuration after the first machine has halted in `c`, while the second is in `d`. -/
def second (c : M.Config) (d : N.Config) : (machine M N).Config :=
  ⟨d.state.map fun q => (q.natAdd _).succ, c.inputHead,
    four (buffer c.output) (fun i => if i = -1 then some true else none) c.tape d.tape,
    four (d.inputHead - 1) (d.inputHead - 1) c.head d.head, d.output⟩

/-- Where the extra heads are while the first machine prints. -/
def position (c : M.Config) : ℤ := c.output.length - if c.state.isSome then 0 else 1

theorem write_same (tape : ℤ → Option Bool) (h : ℤ) : (fun i => if i = h then tape h else tape i) = tape := by
  funext i
  split_ifs with e <;> simp [e]

theorem config_eq {c d : M.Config} (state : c.state = d.state) (input : c.inputHead = d.inputHead) (output : c.output = d.output)
    (tape : c.tape = d.tape) (head : c.head = d.head) : c = d := by
  cases c; cases d; simp_all

variable {x : List Bool} {c : M.Config}

theorem step_first {q : Fin M.states} (running : c.state = some q) :
    (machine M N).step x (first N c (position c)) = first N (M.step x c) (position (M.step x c)) := by
  have move (p : Option Bool) (next : Option (Fin M.states)) : (c.output.length : ℤ) + (printingMove p.isSome next.isSome).offset =
      (c.output ++ p.toList).length - if next.isSome then 0 else 1 := by
    cases p <;> cases next <;> simp [printingMove, Move.offset, sub_eq_add_neg]
  have stay : Move.stay.offset = 0 := rfl
  refine config_eq ?_ ?_ ?_ (eq_four ?_ ?_ (fun k => ?_) fun k => ?_) (eq_four ?_ ?_ (fun k => ?_) fun k => ?_) <;>
    simp only [step, first, position, running, firstState, Option.elim_some, Fin.cons_succ, Fin.append_left, four_buffer, four_mark,
      four_first, four_second, Option.isSome_some, ite_true, sub_zero, move, stay, add_zero, ite_self, ← buffer_append,
      Option.toList_none, List.append_nil]

theorem rewind (input : c.inputHead ≤ x.length + 1) (halted : c.state = none) (i : ℕ) (hi : i ≤ c.output.length) :
    ((machine M N).step x)^[i + 1] (first N c (i - 1)) = second c (N.run c.output 0) := by
  induction i with
  | zero =>
    have blank : buffer c.output (-1) = none := rfl
    show (machine M N).step x (first N c (-1)) = _
    refine config_eq ?_ ?_ ?_ (eq_four ?_ ?_ (fun k => ?_) fun k => ?_) (eq_four ?_ ?_ (fun k => ?_) fun k => ?_) <;>
      simp only [step, first, second, run, halted, firstState, Option.elim_none, Fin.cons_zero, four_buffer, four_mark, four_first,
        four_second, blank, ite_true, Move.offset, add_zero, ite_self, write_same, Option.toList_none, List.append_nil, Option.map_some]
    all_goals first | omega | exact write_same (buffer c.output) (-1)
  | succ i ih =>
    have full : buffer c.output (((i + 1 : ℕ) : ℤ) - 1) ≠ none := mt buffer_eq_none.1 (by omega)
    rw [Function.iterate_succ_apply, ← ih (by omega)]
    refine congrArg _ (config_eq ?_ ?_ ?_ (eq_four ?_ ?_ (fun k => ?_) fun k => ?_) (eq_four ?_ ?_ (fun k => ?_) fun k => ?_)) <;>
      simp only [step, first, halted, firstState, Option.elim_none, Fin.cons_zero, four_buffer, four_mark, four_first,
        four_second, ite_eq_right full, Move.offset, add_zero, ite_self, write_same, Option.toList_none, List.append_nil]
    all_goals omega

theorem step_second {d : N.Config} (input : c.inputHead ≤ x.length + 1) (inside : d.inputHead ≤ c.output.length + 1) :
    (machine M N).step x (second c d) = second c (N.step c.output d) := by
  cases running : d.state with
  | none => rw [step_of_halted running, step_of_halted (by simp [second, running])]
  | some q =>
    have move (m : Move) : (d.inputHead : ℤ) - 1 +
        (readingMove m (inputCell c.output d.inputHead) (if (d.inputHead : ℤ) - 1 = -1 then some true else none)).offset =
        (min (d.inputHead + m.offset).toNat (c.output.length + 1) : ℕ) - 1 := by
      have unmarked (i : ℤ) : (if i = -1 then some true else none) = none ↔ i ≠ -1 := by simp
      cases m <;> simp only [readingMove, ← buffer_pred, buffer_eq_none, unmarked, apply_ite Move.offset] <;>
        simp only [Move.offset] <;> omega
    have stay : Move.stay.offset = 0 := rfl
    refine config_eq ?_ ?_ ?_ (eq_four ?_ ?_ (fun k => ?_) fun k => ?_) (eq_four ?_ ?_ (fun k => ?_) fun k => ?_) <;>
      simp only [step, second, running, Option.map_some, Fin.cons_succ, Fin.append_right, four_buffer, four_mark, four_first,
        four_second, stay, add_zero, write_same, write_same fun i => if i = -1 then some true else none]
    all_goals first | omega | simp only [buffer_pred, move]

theorem run_first (N : TuringMachine) (x : List Bool) (s : ℕ) :
    ∃ u ≤ s, (machine M N).run x u = first N (M.run x s) (position (M.run x s)) := by
  induction s with
  | zero =>
    exact ⟨0, le_rfl, config_eq rfl rfl rfl
      (eq_four (funext fun i => by simp [run, buffer]) rfl (fun _ => rfl) fun _ => rfl) (eq_four rfl rfl (fun _ => rfl) fun _ => rfl)⟩
  | succ s ih =>
    obtain ⟨u, le, eq⟩ := ih
    cases state : (M.run x s).state with
    | none => exact ⟨u, by omega, by rw [run_succ, step_of_halted state, eq]⟩
    | some q => exact ⟨u + 1, by omega, by rw [run_succ, run_succ, eq, step_first state]⟩

end Composition

open Composition in
/-- **Composition.** One machine runs `N` on the output of `M`, in about the sum of their times. -/
theorem exists_comp : ∃ C : TuringMachine, ∀ {x y z : List Bool} {s t : ℕ},
    M.Outputs x y s → N.Outputs y z t → C.Outputs x z (2 * s + 1 + t) := by
  refine ⟨machine M N, fun {x y z s t} hM hN => ?_⟩
  have short := hM.length_le
  obtain ⟨halted, rfl⟩ := hM
  obtain ⟨u, le, printed⟩ := run_first (M := M) N x s
  have simulates (t : ℕ) : (machine M N).run x (u + ((M.run x s).output.length + 1) + t) =
      second (M.run x s) (N.run (M.run x s).output t) := by
    induction t with
    | zero =>
      rw [Nat.add_zero, run_add, printed, ← rewind (M.inputHead_le x s) halted _ le_rfl, position, halted]
      rfl
    | succ t ih => rw [← Nat.add_assoc _ t, run_succ, ih, step_second (M.inputHead_le x s) (N.inputHead_le _ t), run_succ]
  refine Outputs.mono (t := u + ((M.run x s).output.length + 1) + t) ?_ (by omega)
  rw [Outputs, simulates]
  exact ⟨congrArg (Option.map _) hN.1, hN.2⟩

end Complexity.TuringMachine
