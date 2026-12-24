import OneInstance.Cost.Distributions

/-!
# The costs of programs add

A program can run another as a subroutine, at no extra cost. It connects the inputs of the subroutine to its own wires, and
gives it memories that have not been used yet.
-/

noncomputable section
namespace OneInstance
open Complexity

variable {X Q R Y : Type} {s t : State X} {c d : ℕ}

/-! ## States from which a subroutine can start -/

/-- The two constants are on wires, and all but finitely many memories are still empty. -/
structure State.Ready (s : State X) : Prop where
  constants : ∀ c, (fun _ => c) ∈ s.wires
  unused : ∃ first, ∀ x m address, first ≤ m → s.memories x (m, address) = []

theorem State.start_ready [Bits X] : (State.start X).Ready := ⟨const_mem_inputs, 0, fun _ _ _ _ => rfl⟩

theorem Step.wires_subset (step : Step s c t) : s.wires ⊆ t.wires := by
  cases step
  exacts [Set.subset_insert _ _, subset_rfl, Set.subset_union_left]

theorem Step.ready (step : Step s c t) (ready : s.Ready) : t.Ready := by
  refine ⟨fun c => step.wires_subset (ready.constants c), ?_⟩
  cases step with
  | gate => exact ready.unused
  | load => exact ready.unused
  | store m =>
    obtain ⟨first, empty⟩ := ready.unused
    refine ⟨first + m + 1, fun x m' address later => (Function.update_of_ne ?_ _ _).trans (empty x m' address (by omega))⟩
    exact fun same => by have : m' = m := congrArg Prod.fst same; omega

theorem State.Holds.prodMk [Bits Q] [Bits R] {f : X → Q} {g : X → R} (left : s.Holds f) (right : s.Holds g) :
    s.Holds fun x => (f x, g x)
  | .inl j => left j
  | .inr j => right j

/-- Wires that are there can be copied and rearranged. -/
theorem State.Holds.rewire [Bits Q] [Bits R] {f : X → Q} {g : Q → R} (holds : s.Holds f) (ready : s.Ready)
    (wired : IsProj g) : s.Holds fun x => g (f x) :=
  fun j => comp_mem_of_mem_inputs holds ready.constants (wired j)

/-! ## Subroutines -/

/-- The state `s` contains the state `sub` of a subroutine whose input is `input x` and whose memories are numbered from
`first`. -/
structure State.Contains (s : State X) (sub : State Q) (input : X → Q) (first : ℕ) : Prop where
  wires : ∀ w ∈ sub.wires, (fun x => w (input x)) ∈ s.wires
  memories : ∀ x m address, s.memories x (first + m, address) = sub.memories (input x) (m, address)

theorem State.Ready.contains_start [Bits Q] {input : X → Q} (ready : s.Ready) (holds : s.Holds input) :
    ∃ first, s.Contains (.start Q) input first :=
  ready.unused.imp fun _ empty =>
    ⟨fun _ mem => comp_mem_of_mem_inputs holds ready.constants mem, fun x _ address => empty x _ address (by omega)⟩

/-- The caller can carry out each instruction of the subroutine, at the same cost. -/
theorem Step.simulate {sub sub' : State Q} {input : X → Q} {first : ℕ} (step : Step sub c sub')
    (inside : s.Contains sub input first) : ∃ t, Step s c t ∧ t.Contains sub' input first := by
  have onWires {l : List (Q → F2)} (mem : ∀ w ∈ l, w ∈ sub.wires) : ∀ w ∈ l.map fun w x => w (input x), w ∈ s.wires :=
    List.forall_mem_map.2 fun w h => inside.wires w (mem w h)
  cases step with
  | gate op left right =>
    refine ⟨_, .gate op (inside.wires _ left) (inside.wires _ right), ?_, inside.memories⟩
    rintro w (rfl | mem)
    exacts [.inl rfl, .inr (inside.wires w mem)]
  | store m address word mem =>
    have step := Step.store (s := s) (first + m) _ _ (List.map_append ▸ onWires mem)
    simp only [List.length_map] at step
    refine ⟨_, step, inside.wires, fun x m' address' => ?_⟩
    simp [Function.update_apply, inside.memories, Function.comp_def]
  | load m address width mem =>
    have step := Step.load (s := s) (first + m) _ width (onWires mem)
    simp only [List.length_map] at step
    refine ⟨_, step, ?_, inside.memories⟩
    rintro w (mem | ⟨i, rfl⟩)
    exacts [.inl (inside.wires w mem), .inr ⟨i, by simp [inside.memories, Function.comp_def]⟩]

variable [Bits R] [Bits Y] {g : X → Y}

theorem Reaches.mono (h : Reaches g s c) (le : c ≤ d) : Reaches g s d := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction h with
  | stop holds => exact .stop holds
  | step step _ rest => exact Nat.add_assoc .. ▸ .step step rest

/-- Calling a subroutine: its output appears on the wires, and no wire is lost. -/
theorem HasProgram.call [Bits Q] {f : Q → R} {input : X → Q} (subroutine : HasProgram f c) (ready : s.Ready)
    (holds : s.Holds input)
    (rest : ∀ t : State X, t.Ready → s.wires ⊆ t.wires → (t.Holds fun x => f (input x)) → Reaches g t d) :
    Reaches g s (c + d) := by
  obtain ⟨first, inside⟩ := ready.contains_start holds
  clear holds
  unfold HasProgram at subroutine
  generalize State.start Q = sub at subroutine inside
  induction subroutine generalizing s with
  | stop done => exact (rest s ready subset_rfl fun j => inside.wires _ (done j)).mono (Nat.le_add_left _ _)
  | step step _ goOn =>
    obtain ⟨t, step, inside⟩ := step.simulate inside
    rw [Nat.add_assoc]
    exact .step step (goOn (step.ready ready) (fun u ready more => rest u ready (step.wires_subset.trans more)) inside)

/-- Every circuit is a program of the same cost. -/
theorem HasProgram.of_hasCirc [Bits X] (circuit : HasCirc g c) : HasProgram g c := by
  obtain ⟨n, small, wires, gates, holds⟩ := circuit
  suffices ∀ d, Reaches g ⟨wires, fun _ _ => []⟩ d → Reaches g (.start X) (n + d) from (this 0 (.stop holds)).mono small
  clear holds small
  induction gates with
  | start => exact fun d rest => rest.mono (by omega)
  | gate op _ left right before =>
    exact fun d rest => (before _ (.step (.gate (s := ⟨_, fun _ _ => []⟩) op left right) rest)).mono (by omega)

theorem programs_composable : (Algorithms.deterministic @HasProgram).Composable where
  circuit small := ⟨_, HasProgram.of_hasCirc small, rfl⟩
  sequence := by
    rintro X Q R S Y _ _ _ _ _ query next _ _ c d wired wired' ⟨f, first, rfl⟩ ⟨g, second, rfl⟩
    refine ⟨fun x => g (next (x, f (query x))), ?_, funext fun x => Law.pure_bind _ _⟩
    refine HasProgram.call first State.start_ready wired fun t ready kept answer => ?_
    have input : t.Holds fun x => x := fun j => kept (bit_mem_inputs j)
    exact HasProgram.call (d := 0) second ready ((input.prodMk answer).rewire ready wired') fun _ _ _ done => .stop done

/-- **The costs of programs add.** -/
theorem programs_costsAdd : programs.CostsAdd :=
  Algorithms.CostsAdd.congr programs_composable.costsAdd (Algorithms.distributions_deterministic @HasProgram)

end OneInstance
