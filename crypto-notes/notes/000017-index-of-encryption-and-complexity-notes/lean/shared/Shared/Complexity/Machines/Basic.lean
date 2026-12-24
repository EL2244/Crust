import Mathlib
import Shared.Complexity.Definitions.TuringMachine

/-! Runs of a Turing machine: a halted machine stays as it is, and heads move one cell at a time. -/

namespace Complexity.TuringMachine

variable {M : TuringMachine} {x y y' : List Bool} {s s' t t' : ℕ}

theorem run_succ (M : TuringMachine) (x : List Bool) (t : ℕ) : M.run x (t + 1) = M.step x (M.run x t) := rfl

theorem run_add (M : TuringMachine) (x : List Bool) (t d : ℕ) : M.run x (t + d) = (M.step x)^[d] (M.run x t) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem step_of_halted {c : M.Config} (h : c.state = none) : M.step x c = c := by simp [step, h]

/-- What the machine does in the configuration `c` if its state is `q`. -/
def act (M : TuringMachine) (x : List Bool) (c : M.Config) (q : Fin M.states) : Action M.states M.tapes :=
  M.action q (inputCell x c.inputHead) fun k => c.tape k (c.head k)

theorem step_of_running {c : M.Config} {q : Fin M.states} (h : c.state = some q) : M.step x c =
    { state := (M.act x c q).next
      inputHead := min (c.inputHead + (M.act x c q).inputMove.offset).toNat (x.length + 1)
      tape := fun k i => if i = c.head k then (M.act x c q).write k else c.tape k i
      head := fun k => c.head k + ((M.act x c q).move k).offset
      output := c.output ++ (M.act x c q).print.toList } := by simp [step, h, act]

theorem run_of_halted (h : (M.run x t).state = none) (le : t ≤ t') : M.run x t' = M.run x t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [run_add, Function.iterate_fixed (step_of_halted h)]

theorem Outputs.mono (h : M.Outputs x y t) (le : t ≤ t') : M.Outputs x y t' := by
  rw [Outputs, run_of_halted h.1 le]
  exact h

theorem Outputs.unique (h : M.Outputs x y t) (h' : M.Outputs x y' t') : y = y' :=
  (h.mono (le_max_left t t')).2.symm.trans (h'.mono (le_max_right t t')).2

theorem UsesSpace.mono (h : M.UsesSpace x s) (le : s ≤ s') : M.UsesSpace x s' := fun t k => (h t k).trans le

theorem _root_.Complexity.Move.natAbs_offset_le (m : Move) : m.offset.natAbs ≤ 1 := by cases m <;> decide

theorem natAbs_head_le (M : TuringMachine) (x : List Bool) (t : ℕ) (k : Fin M.tapes) :
    ((M.run x t).head k).natAbs ≤ t := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run_succ]
    cases h : (M.run x t).state with
    | none => rw [step_of_halted h]; omega
    | some q =>
      have := ((M.act x (M.run x t) q).move k).natAbs_offset_le
      rw [step_of_running h]
      dsimp only
      omega

theorem inputHead_le (M : TuringMachine) (x : List Bool) (t : ℕ) : (M.run x t).inputHead ≤ x.length + 1 := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run_succ]
    cases h : (M.run x t).state with
    | none => rwa [step_of_halted h]
    | some q => rw [step_of_running h]; exact min_le_right ..

theorem length_output_le (M : TuringMachine) (x : List Bool) (t : ℕ) : (M.run x t).output.length ≤ t := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run_succ]
    cases h : (M.run x t).state with
    | none => rw [step_of_halted h]; omega
    | some q =>
      rw [step_of_running h]
      cases (M.act x (M.run x t) q).print <;> simp <;> omega

/-- The output only grows. -/
theorem output_prefix (M : TuringMachine) (x : List Bool) (le : t ≤ t') :
    (M.run x t).output <+: (M.run x t').output := by
  induction t', le using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ t' _ ih =>
    rw [run_succ]
    cases h : (M.run x t').state with
    | none => rwa [step_of_halted h]
    | some q => rw [step_of_running h]; exact ih.trans (List.prefix_append ..)

/-- A cell that no head has visited is blank. -/
theorem tape_eq_none {k : Fin M.tapes} {i : ℤ} (h : ∀ u < t, (M.run x u).head k ≠ i) : (M.run x t).tape k i = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have old := ih fun u hu => h u (by omega)
    rw [run_succ]
    cases hs : (M.run x t).state with
    | none => rwa [step_of_halted hs]
    | some q => rw [step_of_running hs]; simp [(h t (by omega)).symm, old]

theorem Outputs.length_le (h : M.Outputs x y t) : y.length ≤ t := h.2 ▸ M.length_output_le x t

/-- Space is at most time. -/
theorem Outputs.usesSpace (h : M.Outputs x y t) : M.UsesSpace x t := fun u k => by
  rcases le_total u t with le | le
  · exact (M.natAbs_head_le x u k).trans le
  · rw [run_of_halted h.1 le]
    exact M.natAbs_head_le x t k

/-- The output, if the machine halts within `t` steps. -/
def result (M : TuringMachine) (x : List Bool) (t : ℕ) : Option (List Bool) :=
  if (M.run x t).state = none then some (M.run x t).output else none

theorem result_eq_some : M.result x t = some y ↔ M.Outputs x y t := by simp [result, Outputs]

end Complexity.TuringMachine
