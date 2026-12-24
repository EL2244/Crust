import RamLinearTime.Programming.Within

/-! # Loops that count their steps

Two forms of the rule `computed_steady` for loops of polynomial length. The number of the step is kept in the state. -/

namespace RamLinearTime

open Complexity.WordRAM

/-- The automaton `A` with a counter that goes up to `N`. The state `s` before step `i` is kept as `s + N i`. -/
def Automaton.counting (A : Automaton) (N : ℕ) : Automaton where
  address _ s := A.address (s / N) (s % N)
  store _ s v := A.store (s / N) (s % N) v
  next _ s v := A.next (s / N) (s % N) v + N * min (s / N + 1) N

namespace Automaton.Below

variable {A : Automaton} {N : ℕ} (h : A.Below N)
include h

theorem counting : (A.counting N).Below (N + N * N) :=
  ⟨fun _ _ => Nat.lt_add_right _ (h.address ..), fun _ _ _ => Nat.lt_add_right _ (h.store ..),
    fun _ _ _ => Nat.add_lt_add_of_lt_of_le (h.next ..) (Nat.mul_le_mul_left N (min_le_right ..))⟩

theorem run_counting {i : ℕ} (le : i ≤ N) :
    (A.counting N).state i / N = i ∧ (A.counting N).state i % N = A.state i ∧ (A.counting N).memory i = A.memory i := by
  induction i with
  | zero => exact ⟨Nat.zero_div N, rfl, rfl⟩
  | succ i ih =>
    obtain ⟨counter, state, memory⟩ := ih (by omega)
    simp only [state_succ, memory_succ, left, found, cell, memory]
    generalize (A.counting N).state i = s at counter state
    simp [Automaton.counting, counter, state, le, Nat.add_mul_div_left _ _ h.pos, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, h.next]

end Automaton.Below

variable {α : Type} {input : α → List ℕ} {T N τ : α → ℕ}

/-- An automaton is run until the first time `τ` at which the number of the step and the state say `stop`. -/
theorem computed_until {A : α → Automaton} (stop : α → ℕ → ℕ → Prop) (steps : (within input T).Steps fun q => A q.1)
    (hN : Computed input T N) (below : ∀ a, (A a).Below (N a))
    (test : ∀ {i s}, (within input T).Num i → (within input T).Num s → (within input T).Test fun q => stop q.1 (i q) (s q))
    (first : ∀ a, ∀ i ≤ τ a, stop a i ((A a).state i) ↔ i = τ a) (short : ∀ a, τ a ≤ N a) (time : Affords (allowance input T) τ) :
    Computed input T τ ∧ (Computed input T fun a => (A a).state (τ a)) ∧ (within input T).Array fun q => (A q.1).memory (τ q.1) := by
  have index := within_index (input := input) (T := T)
  have last (a) := (below a).run_counting (short a)
  obtain ⟨state, memory⟩ := computed_steady (input := input) (T := T) (A := fun a => (A a).counting (N a))
    (fun a s => stop a (s / N a) (s % N a)) (by constructor <;> simp only [Automaton.counting] <;> const_time)
    (fun _ _ => ⟨rfl, rfl, rfl⟩) (hN.add (hN.mul hN)) (fun a => (below a).counting) (by const_time)
    (fun a i le => by simp only [(below a).run_counting (le.trans (short a)), first a i le]) time
  exact ⟨(state.div hN).congr fun q => (last q.1).1.symm, (state.mod hN).congr fun q => (last q.1).2.1.symm,
    by simpa only [last] using memory⟩

/-- An automaton is run for a given number of steps. -/
theorem computed_run {A : α → Automaton} (steps : (within input T).Steps fun q => A q.1) (hN : Computed input T N)
    (below : ∀ a, (A a).Below (N a)) (clock : Computed input T τ) (time : Affords T τ) :
    (Computed input T fun a => (A a).state (τ a)) ∧ (within input T).Array fun q => (A q.1).memory (τ q.1) :=
  (computed_until (N := fun a => N a + τ a) (fun a i _ => i = τ a) steps (hN.add clock) (fun a => (below a).mono (Nat.le_add_right ..))
    (fun hi _ => hi.eq clock) (fun _ _ _ => .rfl) (fun _ => Nat.le_add_left ..) time.allowance).2

/-- The first time `τ` at which a sequence `1, F 1, F (F 1), …` reaches `goal`, and its value then. -/
theorem computed_search {goal : α → ℕ} (u F : α → ℕ → ℕ) (hF : (within input T).Array fun q => F q.1) (hgoal : Computed input T goal)
    (hN : Computed input T N) (start : ∀ a, u a 0 = 1) (step : ∀ a, ∀ i < τ a, F a (u a i) = u a (i + 1))
    (reaches : ∀ a i, goal a ≤ u a i ↔ τ a ≤ i) (small : ∀ a, ∀ i ≤ τ a, i ≤ N a ∧ u a i ≤ N a)
    (time : Affords (allowance input T) τ) : Computed input T τ ∧ Computed input T fun a => u a (τ a) := by
  let A (a : α) : Automaton := ⟨fun _ _ => 0, fun _ _ _ => 0, fun i s _ => min (F a (if i = 0 then 1 else s)) (N a)⟩
  have follows (a i) (le : i ≤ τ a) : (if i = 0 then 1 else (A a).state i) = u a i := by
    induction i with
    | zero => exact (start a).symm
    | succ i ih =>
      change min (F a _) _ = _
      rw [← Automaton.state, ih (by omega), step a i le, min_eq_left (small a _ le).2]
  obtain ⟨clock, state, -⟩ := computed_until (input := input) (T := T) (A := A) (N := fun a => N a + 1)
    (fun a i s => goal a ≤ if i = 0 then 1 else s) (by constructor <;> simp only [A] <;> const_time) (by const_time)
    (fun a => by constructor <;> simp [A]) (by const_time) (fun a i le => by rw [follows a i le, reaches]; omega)
    (fun a => Nat.le_succ_of_le (small a _ le_rfl).1) time
  exact ⟨clock, .congr (by const_time) fun q => (follows q.1 _ le_rfl).symm⟩

end RamLinearTime
