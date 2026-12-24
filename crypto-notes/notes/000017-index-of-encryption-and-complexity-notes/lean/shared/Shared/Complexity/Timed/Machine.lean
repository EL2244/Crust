import Shared.Complexity.Timed.Program

/-! From a program to a Turing machine. The input is not copied: the unread part of the input tape serves as the bottom of
one of the stacks. -/

noncomputable section

namespace Complexity.Timed

open Function

variable {K : Type} [DecidableEq K]

/-- The stack `inp` holds `x`, and the others are empty. -/
def initial (inp : K) (x : List Bool) : Store K := update (fun _ => []) inp x

/-- The stacks `s` are the stacks `u`, with the input from the position `i` on put underneath the stack `inp`. -/
def Reads (inp : K) (x : List Bool) (i : ℕ) (u s : Store K) : Prop :=
  ∃ j ≤ x.length, i = j + 1 ∧ s = update u inp (u inp ++ x.drop j)

/-- The tops of `s`, given the cell under the input head and the tops of `u`. -/
def view (inp : K) (cell : Option Bool) (t : K → Option Bool) : K → Option Bool := update t inp ((t inp).or cell)

/-- The input head advances when a bit is popped from the input. -/
def advance : StackOp → Option Bool → Move
  | .pop, none => .right
  | _, _ => .stay

variable {inp out : K} {x y : List Bool} {u s s' : Store K} {m n : ℕ}

theorem Reads.initial (inp : K) (x : List Bool) : Reads inp x 1 (fun _ => []) (initial inp x) := ⟨0, Nat.zero_le _, rfl, rfl⟩

theorem Reads.view_eq {i : ℕ} (h : Reads inp x i u s) : view inp (TuringMachine.inputCell x i) (tops u) = tops s := by
  obtain ⟨j, -, rfl, rfl⟩ := h
  funext k
  by_cases hk : k = inp <;> simp [view, tops, TuringMachine.inputCell, hk]

theorem Reads.step {i : ℕ} (h : Reads inp x i u s) (op : K → StackOp) :
    Reads inp x (min (i + (advance (op inp) (tops u inp)).offset).toNat (x.length + 1)) (applyOps op u) (applyOps op s) := by
  obtain ⟨j, le, rfl, rfl⟩ := h
  suffices ∃ j' ≤ x.length, min ((j + 1 : ℕ) + (advance (op inp) (u inp).head?).offset).toNat (x.length + 1) = j' + 1 ∧
      (op inp).apply (u inp ++ x.drop j) = (op inp).apply (u inp) ++ x.drop j' from
    this.imp fun j' ⟨le, head, eq⟩ => ⟨le, head, funext fun k => by by_cases hk : k = inp <;> simp [applyOps, hk, eq]⟩
  cases op inp <;> cases u inp
  case pop.nil =>
    refine ⟨min (j + 1) x.length, by omega, by simp only [advance, List.head?_nil, Move.offset]; omega, ?_⟩
    rcases le.lt_or_eq with lt | rfl
    · simp [StackOp.apply, min_eq_left (Nat.succ_le_of_lt lt)]
    · simp [StackOp.apply]
  all_goals exact ⟨j, le, by simp only [advance, List.head?_cons, Move.offset]; omega, rfl⟩

namespace Flowchart

/-- The machine runs the flowchart, and then prints the stack `out`. -/
def stackMachine (F : Flowchart K) (inp out : K) : StackMachine (Option F.State) K where
  start := some F.start
  action q cell own :=
    let t := view inp cell own
    let op := q.elim (fun _ => .pop) (F.op · t)
    { next := q.elim ((t out).map fun _ => none) fun q => some (F.next q t)
      inputMove := advance (op inp) (own inp)
      op := op
      print := q.elim (t out) fun _ => none }

/-- From the state `q` and the stacks `s`, this machine prints `y` and halts, within `n` steps. -/
def Prints (F : Flowchart K) (inp out : K) (x : List Bool) (q : Option (Option F.State)) (s : Store K) (y : List Bool)
    (n : ℕ) : Prop :=
  ∀ i u o, Reads inp x i u s → ∃ k ≤ n, ∃ i' u', ((F.stackMachine inp out).step x)^[k] ⟨q, i, u, o⟩ = ⟨none, i', u', o ++ y⟩

variable {F : Flowchart K}

theorem Prints.step {q : Option F.State}
    (h : F.Prints inp out x (q.elim ((tops s out).map fun _ => none) fun q => some (F.next q (tops s)))
      (applyOps (q.elim (fun _ => .pop) (F.op · (tops s))) s) y n) :
    F.Prints inp out x (some q) s ((q.elim (tops s out) fun _ => none).toList ++ y) (n + 1) := by
  intro i u o reads
  obtain ⟨k, le, i', u', eq⟩ := h _ _ (o ++ (q.elim (tops s out) fun _ => none).toList) (reads.step _)
  refine ⟨k + 1, by omega, i', u', ?_⟩
  rw [← List.append_assoc, ← eq, ← reads.view_eq]
  rfl

theorem prints_stack (s : Store K) : F.Prints inp out x (some none) s (s out) ((s out).length + 1) := by
  induction h : s out generalizing s with
  | nil =>
    have := Prints.step (F := F) (inp := inp) (out := out) (x := x) (q := none) (s := s) (y := []) (n := 0)
    simp only [tops, h] at this
    exact this fun i u o _ => ⟨0, le_rfl, i, u, by simp⟩
  | cons b l ih =>
    have := Prints.step (F := F) (inp := inp) (out := out) (x := x) (q := none) (s := s) (y := l) (n := l.length + 1)
    simp only [tops, h] at this
    exact this (ih _ (by simp [applyOps, StackOp.apply, h]))

theorem RunsFrom.prints {q} (h : F.RunsFrom q s s' m) (rest : F.Prints inp out x (some none) s' y n) :
    F.Prints inp out x (some q) s y (n + m) := by
  induction h with
  | done => exact fun i u o reads => (rest i u o reads).imp fun _ => And.imp_left Nat.le_add_right_of_le
  | @step q _ _ _ _ ih => exact Prints.step (q := some q) (ih rest)

/-- A Turing machine does what a flowchart does. -/
theorem exists_machine [Finite K] (F : Flowchart K) (inp out : K) : ∃ M : TuringMachine,
    ∀ x s n, F.Runs (initial inp x) s n → M.Outputs x (s out) (2 * ((s out).length + 1 + n)) := by
  obtain ⟨M, time, -⟩ := (F.stackMachine inp out).exists_machine
  refine ⟨M, fun x s n h => ?_⟩
  obtain ⟨k, le, i, u, (eq : (F.stackMachine inp out).run x k = _)⟩ :=
    RunsFrom.prints h (prints_stack (out := out) s) _ _ [] (.initial inp x)
  exact ((time x _ k).2 (by rw [eq]; exact ⟨rfl, rfl⟩)).mono (by omega)

end Flowchart

theorem withScratch_initial : withScratch m (initial inp x) = initial (.inl inp) x := by
  funext k
  cases k <;> simp [withScratch, initial, update_apply]

/-- **A program is as good as a Turing machine.** -/
theorem Prog.inTime [Finite K] {α : Type} {i o : α → List Bool} {T : α → ℕ} (p : Prog K) (ne : out ≠ inp)
    (h : ∀ a, Ends p (initial inp (i a)) 0 fun s t => s out = o a ∧ t ≤ T a) : InTime i o T := by
  obtain ⟨M, hM⟩ := (p.compile p.overhead).exists_machine (.inl inp) (.inl out)
  refine ⟨M, 4 * p.overhead + 2, fun a => ?_⟩
  obtain ⟨s, n, run, result, time⟩ := h a
  have runs := (run.compile le_rfl).mono (Nat.mul_le_mul_left _ (by omega : n ≤ T a))
  have short : (o a).length ≤ p.overhead * T a := by
    simpa [withScratch, initial, ne, result] using runs.length_le (.inl out)
  have outputs := hM _ _ _ (withScratch_initial (inp := inp) ▸ runs)
  rw [show withScratch p.overhead s (.inl out) = o a from result] at outputs
  exact outputs.mono (by rw [Nat.add_mul, Nat.mul_assoc]; omega)

end Complexity.Timed
