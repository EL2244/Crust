import Shared.Complexity.Timed.Flowchart

/-!
# A Turing machine as a subroutine

A flowchart runs a machine on the content of one stack and puts the output on another, in time proportional to that of
the machine. The cells under the heads are kept in the state, and each half of a tape on two scratch stacks, which mark
its zeros and its ones. The scratch stacks are emptied afterwards, so the subroutine can be called again.
-/

noncomputable section

namespace Complexity.Timed

open Function Flowchart

/-! ## One work tape -/

/-- The stack `half right b` marks the cells that hold `b`, to the right or to the left of the head, nearest first. -/
def Halves (tape : ℤ → Option Bool) (head : ℤ) (half : (right b : Bool) → List Bool) : Prop :=
  ∀ right b (i : ℕ) (j : ℤ), j = cond right (head + i + 1) (head - i - 1) →
    (half right b)[i]?.getD false = decide (tape j = some b)

/-- What happens to these stacks when the head writes `w` and moves. -/
def halfOp (w : Option Bool) : Move → (right b : Bool) → StackOp
  | .stay, _, _ => .keep
  | .right, true, _ | .left, false, _ => .pop
  | .right, false, b | .left, true, b => .push (w = some b)

/-- The content of a cell, given the two marks. -/
def ofMarks (top : Bool → Option Bool) : Option Bool :=
  if (top true).getD false then some true else if (top false).getD false then some false else none

/-- The cell on which the head arrives. -/
def nextCell (w : Option Bool) (top : (right b : Bool) → Option Bool) : Move → Option Bool
  | .stay => w
  | .left => ofMarks (top false)
  | .right => ofMarks (top true)

variable {tape : ℤ → Option Bool} {head : ℤ} {half : Bool → Bool → List Bool}

theorem Halves.step (h : Halves tape head half) (w : Option Bool) (mv : Move) :
    Halves (fun j => if j = head then w else tape j) (head + mv.offset) fun r b => (halfOp w mv r b).apply (half r b) := by
  intro r b i j hj
  have old (r : Bool) (i : ℕ) (hj : j = cond r (head + i + 1) (head - i - 1)) :
      (half r b)[i]?.getD false = decide ((if j = head then w else tape j) = some b) := by
    rw [h r b i j hj, ite_eq_right (by cases r <;> simp only [cond] at hj <;> omega)]
  have new (hj : j = head) : decide (w = some b) = decide ((if j = head then w else tape j) = some b) := by rw [ite_eq_left hj]
  cases mv <;> cases r <;> simp only [Move.offset, cond] at hj
  case stay.false | stay.true => exact old _ i (by simp only [cond]; omega)
  case left.false | right.true =>
    simp only [halfOp, StackOp.apply, List.getElem?_tail]
    exact old _ (i + 1) (by simp only [cond]; omega)
  case left.true | right.false =>
    obtain _ | i := i
    · exact new (by omega)
    · exact old _ i (by simp only [cond]; omega)

theorem Halves.nextCell (h : Halves tape head half) (w : Option Bool) (mv : Move) :
    nextCell w (fun r b => (half r b).head?) mv = if head + mv.offset = head then w else tape (head + mv.offset) := by
  have read (r j) (hj : j = cond r (head + (0 : ℕ) + 1) (head - (0 : ℕ) - 1)) :
      ofMarks (fun b => (half r b).head?) = tape j := by
    simp only [ofMarks, List.head?_eq_getElem?, h r _ 0 j hj]
    rcases tape j with _ | _ | _ <;> rfl
  cases mv
  · exact (read false (head + -1) (by simp; omega)).trans (ite_eq_right (by simp [Move.offset])).symm
  · simp [Timed.nextCell, Move.offset]
  · exact (read true (head + 1) (by simp)).trans (ite_eq_right (by simp [Move.offset])).symm

/-! ## The input tape -/

/-- The input head is at position `i` of `x`. It has passed the bits `seen` and is on the first of `rest`, unless `i = 0`. -/
def InputAt (x : List Bool) (i : ℕ) (seen rest : List Bool) : Prop := x = seen.reverse ++ rest ∧ i - 1 = seen.length

/-- What happens to `seen` and `rest` when the input head moves, and whether it is at position 0 afterwards. -/
def inputOps (atZero : Bool) (seen rest : Option Bool) : Move → StackOp × StackOp × Bool
  | .stay => (.keep, .keep, atZero)
  | .left => (.pop, seen.elim .keep .push, seen.isNone)
  | .right => if atZero then (.keep, .keep, false) else (rest.elim .keep .push, .pop, false)

variable {x y seen rest : List Bool} {i t : ℕ}

theorem InputAt.cell (h : InputAt x i seen rest) :
    (if decide (i = 0) then none else rest.head?) = TuringMachine.inputCell x i := by
  obtain ⟨rfl, hi⟩ := h
  cases i <;> simp_all [TuringMachine.inputCell, List.head?_eq_getElem?, List.getElem?_append_right]

theorem InputAt.step (h : InputAt x i seen rest) (mv : Move) :
    let i' := min (i + mv.offset).toNat (x.length + 1)
    let ops := inputOps (i = 0) seen.head? rest.head? mv
    InputAt x i' (ops.1.apply seen) (ops.2.1.apply rest) ∧ ops.2.2 = decide (i' = 0) := by
  obtain ⟨rfl, hi⟩ := h
  cases mv
  · cases seen <;> simp [InputAt, inputOps, StackOp.apply, Move.offset] at hi ⊢ <;> omega
  · simp [InputAt, inputOps, StackOp.apply, Move.offset]
    omega
  · by_cases zero : i = 0 <;> cases rest <;> simp [InputAt, inputOps, StackOp.apply, Move.offset, zero] <;> omega

/-! ## The whole machine -/

/-- The scratch stacks for a machine of at most `m` tapes. -/
inductive Scratch (m : ℕ)
  | seen | printed | half (tape : Fin m) (right b : Bool)
deriving DecidableEq

variable {K : Type} [DecidableEq K] {m : ℕ}

instance : Finite (Scratch m) :=
  .of_surjective (α := Bool ⊕ Fin m × Bool × Bool)
    (Sum.elim (cond · .seen .printed) fun p => .half p.1 p.2.1 p.2.2) fun
      | .seen => ⟨.inl true, rfl⟩
      | .printed => ⟨.inl false, rfl⟩
      | .half j r b => ⟨.inr (j, r, b), rfl⟩

/-- The stacks `s` together with empty scratch stacks. -/
def withScratch (m : ℕ) (s : Store K) : Store (K ⊕ Scratch m) := Sum.elim s fun _ => []

/-- The step-by-step simulation of `M` on the content of the stack `src`. -/
@[reducible] def simulate (M : TuringMachine) (m : ℕ) (src : K) : Flowchart (K ⊕ Scratch m) where
  State := Fin M.states × Bool × (Fin M.tapes → Option Bool)
  start := (M.start, false, fun _ => none)
  op q t :=
    let a := M.action q.1 (if q.2.1 then none else t (.inl src)) q.2.2
    let input := inputOps q.2.1 (t (.inr .seen)) (t (.inl src)) a.inputMove
    fun
    | .inl k => if k = src then input.2.1 else .keep
    | .inr .seen => input.1
    | .inr .printed => a.print.elim .keep .push
    | .inr (.half j r b) => if h : j.val < M.tapes then halfOp (a.write ⟨j, h⟩) (a.move ⟨j, h⟩) r b else .keep
  next q t :=
    let a := M.action q.1 (if q.2.1 then none else t (.inl src)) q.2.2
    a.next.map fun q' => (q', (inputOps q.2.1 (t (.inr .seen)) (t (.inl src)) a.inputMove).2.2, fun j =>
      if h : j.val < m then nextCell (a.write j) (fun r b => t (.inr (.half ⟨j, h⟩ r b))) (a.move j) else none)

variable {M : TuringMachine} {src dst : K} {s : Store K}

/-- The stacks `u` stand for the configuration `c`, in a simulation that began with the stacks `s`. -/
structure Simulates (src : K) (s : Store K) (c : M.Config) (u : Store (K ⊕ Scratch m)) : Prop where
  others : ∀ k ≠ src, u (.inl k) = s k
  input : InputAt (s src) c.inputHead (u (.inr .seen)) (u (.inl src))
  printed : u (.inr .printed) = c.output.reverse
  halves : ∀ j (h : j.val < m), Halves (c.tape j) (c.head j) fun r b => u (.inr (.half ⟨j, h⟩ r b))

theorem Simulates.runsFrom (fits : M.tapes ≤ m) {c : M.Config} {u : Store (K ⊕ Scratch m)} (h : Simulates src s c u)
    (halts : ((M.step (s src))^[t] c).state = none) : ∃ u', Simulates src s ((M.step (s src))^[t] c) u' ∧
      (simulate M m src).RunsFrom (c.state.map fun q => (q, c.inputHead = 0, fun j => c.tape j (c.head j))) u u' t := by
  induction t generalizing c u with
  | zero => exact ⟨u, h, by rw [show c.state = none from halts]; exact .done⟩
  | succ t ih =>
    cases hq : c.state with
    | none => exact ⟨u, by rwa [iterate_fixed (TuringMachine.step_of_halted hq)], .done⟩
    | some q =>
      have same : M.action q (if decide (c.inputHead = 0) then none else tops u (.inl src))
          (fun j => c.tape j (c.head j)) = M.act (s src) c q := by rw [tops, h.input.cell]; rfl
      have input := h.input.step (M.act (s src) c q).inputMove
      refine (ih (c := M.step (s src) c) (u := applyOps ((simulate M m src).op
        (q, c.inputHead = 0, fun j => c.tape j (c.head j)) (tops u)) u) ?_ halts).imp fun _ =>
          And.imp_right (.step_to _ ?_ rfl)
      · rw [TuringMachine.step_of_running hq]
        simp only [same]
        refine ⟨fun k hk => ?_, ?_, ?_, fun j hj => ?_⟩
        · simpa [applyOps, hk, StackOp.apply] using h.others k hk
        · simpa only [applyOps, ite_true, tops] using input.1
        · cases hp : (M.act (s src) c q).print <;> simp [applyOps, h.printed, StackOp.apply]
        · simpa only [applyOps, j.2, dite_true] using (h.halves j hj).step _ _
      · rw [TuringMachine.step_of_running hq]
        simp only [same]
        congr 1
        funext q'
        refine congrArg (q', ·) (Prod.ext input.2 (funext fun j => ?_))
        exact (dite_eq_left (j.2.trans_le fits)).trans ((h.halves j _).nextCell ..)

/-- The stacks that are emptied at the end of a call. -/
def stale (dst : K) (keep : Bool) : K ⊕ Scratch m → Bool
  | .inl k => k = dst && !keep
  | .inr (.half ..) => true
  | .inr _ => false

/-- Run `M` on the stack `src`, restore that stack, clean up, and put the output on top of the stack `dst`. The old content
of `dst` is dropped unless `keep` is set. -/
def subroutine (M : TuringMachine) (m : ℕ) (src dst : K) (keep : Bool) : Flowchart (K ⊕ Scratch m) :=
  (simulate M m src).seq <| (pour (.inr .seen) (.inl src)).seq <|
    (drain (stale dst keep)).seq (pour (.inr .printed) (.inl dst))

theorem runs_subroutine (fits : M.tapes ≤ m) (h : M.Outputs (s src) y t) (dst : K) (keep : Bool) :
    (subroutine M m src dst keep).Runs (withScratch m s) (withScratch m (update s dst (y ++ if keep then s dst else [])))
      (4 * t + (if keep then 0 else (s dst).length) + 3) := by
  have run : (M.step (s src))^[t] (M.run (s src) 0) = M.run (s src) t := by rw [← TuringMachine.run_add, Nat.zero_add]
  have start : Simulates src s (M.run (s src) 0) (withScratch m s) :=
    ⟨fun _ _ => rfl, ⟨rfl, rfl⟩, rfl, fun _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨u, hu, (first : (simulate M m src).Runs _ u t)⟩ := start.runsFrom fits (run ▸ h.1)
  rw [run] at hu
  have low (k : Scratch m) : (u (.inr k)).length ≤ t := by simpa [withScratch] using first.length_le (.inr k)
  let v : Store (K ⊕ Scratch m) := Sum.elim s fun k => if k = .seen then [] else u (.inr k)
  have restore : (pour (.inr .seen) (.inl src)).Runs u v (t + 1) := by
    refine ((runs_pour Sum.inr_ne_inl u).mono (Nat.succ_le_succ (low _))).congr ?_
    rintro (k | k)
    · by_cases hk : k = src <;> simp [v, hk, hu.others, ← hu.input.1]
    · simp [v, update_apply]
  have clean := runs_drain (marked := stale dst keep) (s := v) (n := t + if keep then 0 else (s dst).length) <| by
    rintro (k | _ | _ | _) hk <;> simp [stale] at hk
    · simp [v, hk]
    · exact (low _).trans (Nat.le_add_right ..)
  refine ((runs_seq first (runs_seq restore (runs_seq clean (runs_pour Sum.inr_ne_inl _)))).mono ?_).congr ?_
  · have := low .printed
    simp [stale, v]
    omega
  · rintro (k | _ | _ | _)
    · by_cases hk : k = dst <;> cases keep <;> simp [stale, v, withScratch, hk, hu.printed, h.2]
    all_goals simp [stale, v, withScratch]

end Complexity.Timed
