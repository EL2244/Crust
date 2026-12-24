import EitherKEM.Programs.Classical
import Shared.Probability.Basic
/-!
# A classical solver needs no random function

Each query gets an answer that is built into the program. A table in memory makes sure that a repeated query gets its
old answer again. If the built-in answers are uniform, the program cannot tell the difference.
-/
noncomputable section
namespace EitherKEM
open Classical Function Sum ShannonKEM.KEM
open ShannonKEM (Bit Bits)
variable {W W' In Out : Type} {n m c : ℕ}

/-- One value of a random function may be drawn again. -/
theorem ex_redraw {α β : Type} [Finite α] [DecidableEq α] [Finite β] [Nonempty β] (a : α) (φ : (α → β) → ℝ) :
    (unif (α → β)).ex φ = (unif β).ex fun b => (unif (α → β)).ex fun R => φ (update R a b) := by
  rw [Law.ex_comm, unif_fun]
  exact Law.ex_pi_update _ a φ

namespace LazySampling

/-- Queries to one function from `n` bits to `m` bits, at the cost `c`. -/
abbrev oneFunction (n m c : ℕ) : Interface := ⟨Unit, fun _ => Fin n, fun _ => Fin m, fun _ => c⟩

abbrev Table (n m : ℕ) : Type := Bits (Fin n) → Bits (Fin m)

/-- The memory `[1]` marks the queries so far, and `[2]` has their answers. The other answers come from `R`. -/
def completed (s : State W') (R : Table n m) : Table n m := fun q =>
  if (s.memory ([1], .ofFn q)).getD 0 0 = 0 then R q else fun i => (s.memory ([2], 0 :: .ofFn q)).getD i 0

def run (l : List (Step noQueries W')) (s : State W') : State W' := l.foldl (Step.run fun _ => id) s

/-- The wires of the program, and three more: a flag and the two constants. -/
structure Layout (W W' : Type) where
  wire : W ↪ W'
  spare : Option Bit ↪ W'
  apart : ∀ w b, wire w ≠ spare b

variable (p : Layout W W')

/-- The program's part of the state. The names of its memories start with 0. -/
def inner (s : State W') : State W := ⟨s.wires ∘ p.wire, fun a => s.memory (0 :: a.1, a.2)⟩

theorem inner_write {ι : Type} (s : State W') (v : ι → W) (x : Bits ι) :
    inner p (s.write (p.wire ∘ v) x) = (inner p s).write v x :=
  congrArg (State.mk · _) (extend_comp_embedding p.wire v x s.wires)

/-! ## One query -/

/-- Enter an answer in the table. If the query is marked already, the flag diverts it to an address of no interest. -/
def enter (address : List W') (answer : List Bit) : List (Step noQueries W') :=
  [.gate (fun _ _ => 0) (p.spare none) (p.spare none) (p.spare (some 0)),
    .gate (fun _ _ => 1) (p.spare none) (p.spare none) (p.spare (some 1)),
    .load [1] address fun _ : Fin 1 => p.spare none,
    .store [2] (p.spare none :: address) (answer.map fun b => p.spare (some b)),
    .store [1] address [p.spare (some 1)]]

/-- The memories after these steps. -/
def entered (s : State W') (address answer : List Bit) : List ℕ × List Bit → List Bit :=
  update (update s.memory ([2], (s.memory ([1], address)).getD 0 0 :: address) answer) ([1], address) [1]

theorem run_load_bit (O : noQueries.Oracles) (s : State W') (name address) (w : W') :
    (Step.load name address fun _ : Fin 1 => w).run O s =
      ⟨update s.wires w ((s.memory (name, address.map s.wires)).getD 0 0), s.memory⟩ := write_one s w _

theorem run_enter (address : List W) (answer : List Bit) (s : State W') :
    ∃ wires, run (enter p (address.map p.wire) answer) s = ⟨wires, entered s (address.map (inner p s).wires) answer⟩ ∧
      wires ∘ p.wire = s.wires ∘ p.wire ∧ wires (p.spare (some 0)) = 0 := by
  have kept (wires : Bits W') (b v) : update wires (p.spare b) v ∘ p.wire = wires ∘ p.wire :=
    funext fun w => update_of_ne (p.apart w b) ..
  have constants (flag) : ∀ b, update (update (update s.wires (p.spare (some 0)) 0) (p.spare (some 1)) 1)
      (p.spare none) flag (p.spare (some b)) = b := fun | 0 | 1 => by simp [update_apply]
  simp only [run, enter, List.foldl_cons, List.foldl_nil, run_gate, run_load_bit]
  simp only [Step.run, List.map_cons, List.map_nil, List.map_map, kept, update_self]
  simp only [comp_def, constants, List.map_id']
  exact ⟨_, rfl, (kept ..).trans ((kept ..).trans (kept ..)), constants _ 0⟩

/-- Entering the answer `r` has the same effect as changing `R` at the query. -/
theorem completed_entered (s : State W') (wires : Bits W') (q r) (R : Table n m) :
    completed ⟨wires, entered s (.ofFn q) (.ofFn r)⟩ R = completed s (update R q r) := by
  funext q'
  by_cases same : q' = q
  · subst same
    unfold completed entered
    generalize (s.memory ([1], .ofFn q')).getD 0 0 = flag
    match flag with | 0 | 1 => simp [update_apply]
  · simp [completed, entered, update_apply, same, List.ofFn_injective.ne same]

/-! ## All steps -/

/-- The steps `l r` do what `step` does, if `R` is changed at one place to the built-in answer `r`. -/
def Imitates (l : Bits (Fin m) → List (Step noQueries W')) (step : Step (oneFunction n m c) W) : Prop :=
  (∀ r, ((l r).map Step.cost).sum ≤ step.cost) ∧ ∀ s (score : Table n m → State W → ℝ),
    ((unif _).ex fun R => score (completed s R) (step.run (fun _ => completed s R) (inner p s))) =
      (unif _).ex fun r => (unif _).ex fun R => score (completed (run (l r) s) R) (inner p (run (l r) s))

theorem imitates_query (cheap : 4 * n + 2 * m + 10 ≤ c) (query : Fin n → W) (answer : Fin m ↪ W) :
    Imitates (c := c) p (fun r => enter p ((List.ofFn query).map p.wire) (.ofFn r) ++
      [.load [2] (p.spare (some 0) :: (List.ofFn query).map p.wire) (p.wire ∘ answer)]) (.ask () query answer) := by
  refine ⟨fun r => by simp [enter, Step.cost]; omega, fun s score => ?_⟩
  refine (ex_redraw ((inner p s).wires ∘ query) _).trans (Law.ex_congr _ fun r => Law.ex_congr _ fun R => ?_)
  obtain ⟨wires, runs, kept, zero⟩ := run_enter p (.ofFn query) (.ofFn r) s
  rw [List.map_ofFn (g := (inner p s).wires)] at runs
  have unseen : inner p ⟨wires, entered s (.ofFn ((inner p s).wires ∘ query)) (.ofFn r)⟩ = inner p s :=
    congrArg₂ State.mk kept (funext fun _ => by simp [entered, update_apply])
  rw [← completed_entered s wires, run, List.foldl_append, show List.foldl _ s _ = _ from runs]
  refine congrArg (score _) (Eq.trans ?_ (inner_write p _ answer _).symm)
  rw [unseen]
  refine congrArg ((inner p s).write answer) ((ite_eq_right (by simp [entered])).trans ?_)
  simp only [List.map_cons, List.map_map, kept, zero]
  rw [List.map_ofFn]
  rfl

theorem exists_imitation (cheap : 4 * n + 2 * m + 10 ≤ c) (step : Step (oneFunction n m c) W) :
    ∃ l, Imitates p l step := by
  have plain (step' : Step noQueries W') (cost : step'.cost ≤ step.cost)
      (same : ∀ O s, inner p (step'.run (fun _ => id) s) = step.run O (inner p s))
      (table : ∀ s (R : Table n m), completed (step'.run (fun _ => id) s) R = completed s R) : ∃ l, Imitates p l step :=
    ⟨fun _ => [step'], fun _ => cost, fun s score => Eq.symm <| (Law.ex_const _ _).trans <|
      Law.ex_congr _ fun R => congrArg₂ score (table s R) (same _ s)⟩
  cases step with
  | gate op a b result =>
    exact plain (.gate op (p.wire a) (p.wire b) (p.wire result)) le_rfl
      (fun _ s => inner_write p s (fun _ : Unit => result) _) fun _ _ => rfl
  | load name address word =>
    exact plain (.load (0 :: name) (address.map p.wire) (p.wire ∘ word)) (by simp [Step.cost])
      (fun _ s => (inner_write p s word _).trans (by simp only [List.map_map]; rfl)) fun _ _ => rfl
  | store name address word =>
    refine plain (.store (0 :: name) (address.map p.wire) (word.map p.wire)) (by simp [Step.cost])
      (fun _ s => congrArg (State.mk _) (funext fun _ => ?_)) fun _ _ => funext fun _ => ?_
    · simp [Step.run, inner, update_apply, Prod.ext_iff]
    · simp [Step.run, completed, update_apply]
  | ask _ query answer => exact ⟨_, imitates_query p cheap query answer⟩

/-- Steps that query a random function act like a random list of steps that make no queries. -/
theorem exists_random_steps (cheap : 4 * n + 2 * m + 10 ≤ c) (steps : List (Step (oneFunction n m c) W)) :
    ∃ (Coins : Type) (μ : Law Coins) (l : Coins → List (Step noQueries W')),
      (∀ r, ((l r).map Step.cost).sum ≤ (steps.map Step.cost).sum) ∧ ∀ s (score : State W → ℝ),
      ((unif (Table n m)).ex fun R => score (steps.foldl (Step.run fun _ => completed s R) (inner p s))) =
        μ.ex fun r => score (inner p (run (l r) s)) := by
  induction steps with
  | nil => exact ⟨Unit, .pure (), fun _ => [], fun _ => le_rfl, fun s score => Law.ex_const _ (score (inner p s))⟩
  | cons step steps later =>
    obtain ⟨first, cost, imitates⟩ := exists_imitation p cheap step
    obtain ⟨Coins, μ, rest, cost', same⟩ := later
    refine ⟨_, (unif _).prod μ, fun r => first r.1 ++ rest r.2, fun r => ?_, fun s score => ?_⟩
    · rw [List.map_append, List.sum_append]
      exact Nat.add_le_add (cost _) (cost' _)
    · refine (imitates s fun R st => score (steps.foldl (Step.run fun _ => R) st)).trans ?_
      simp only [same, Law.ex_prod, run, List.foldl_append]

end LazySampling

open LazySampling in
/-- **Lazy sampling.** A classical program with a random function is a distribution on programs without one. -/
theorem exists_random_program (E : ClassicalProgram randomFunction.toInterface In Out) :
    ∃ (Coins : Type) (μ : Law Coins) (M : Coins → ClassicalProgram noQueries In Out), (∀ r, (M r).cost ≤ E.cost) ∧
      ∀ x (score : Bits Out → ℝ), ((unif (Bits (Fin (3 * 1088)) → Bits (Fin 1088))).ex fun R =>
        score (E.run (fun _ => R) x)) = μ.ex fun r => score ((M r).eval x) := by
  let p : Layout (In ⊕ E.Wire) (In ⊕ E.Wire ⊕ Option Bit) :=
    ⟨⟨inl ⧺ inr ∘ inl, by rintro (_ | _) (_ | _) <;> simp⟩, Embedding.inr.trans .inr,
      fun | inl _, _ => inl_ne_inr | inr _, _ => fun wrong => inl_ne_inr (inr_injective wrong)⟩
  obtain ⟨Coins, μ, l, cost, same⟩ :=
    exists_random_steps p (n := 3 * 1088) (m := 1088) (c := 3 * hashGates) (by decide) E.steps
  refine ⟨Coins, μ, fun r => ⟨_, l r, p.wire ∘ E.output⟩, cost, fun x score => ?_⟩
  refine Eq.trans (Law.ex_congr _ fun R => ?_) (same (.start x) fun s => score (s.wires ∘ E.output))
  rw [show inner p (.start x) = .start x from congrArg (State.mk · _) (funext fun | inl _ | inr _ => rfl),
    show completed (.start x) R = R from funext fun _ => ite_eq_left rfl]
  rfl

end EitherKEM
