import ShannonKEM.Definitions.Programs
import ShannonKEM.GeneralForm.Transform
/-!
# Two ways to write a program

A `ClassicalProgram` may overwrite its wires, while every step of a `Program` makes new ones. Each
translates into the other at the same cost, apart from one gate for the constant 0.
-/
noncomputable section
namespace ShannonKEM.KEM.Bridge
open Sum Function
open Transform (IsCircuit)
variable {W ι κ α β In Out : Type}

/-- Writing values on some wires is the same as letting these wires name the new values. -/
theorem comp_extend (g : α → β) (w : κ → W) (a : κ → α) (b : W → α) :
    g ∘ extend w a b = extend w (g ∘ a) (g ∘ b) := by
  funext i
  simp only [comp_apply, extend]
  split <;> rfl

theorem update_memory (m : Memory) (p : List ℕ × List Bit) (word : List Bit) :
    update m p word = fun q => if q = p then word else m q := by
  funext q
  by_cases h : q = p <;> simp [h]

abbrev GatesOnly (steps : List (Step noQueries W)) : Prop :=
  ∀ s ∈ steps, ∃ op a b result, s = .gate op a b result

theorem steps_to_program (output : Out → W) (steps : List (Step noQueries W)) (σ : W → ι) :
    ∃ M : Program Empty Empty Out ι, M.cost 1 ≤ (steps.map Step.cost).sum ∧
      (GatesOnly steps → IsCircuit M) ∧
      ∀ x m, M.run id x m = (steps.foldl (Step.run fun _ => id) ⟨x ∘ σ, m⟩).wires ∘ output := by
  induction steps generalizing ι with
  | nil => exact ⟨.out (σ ∘ output), Nat.le_refl _, fun _ => trivial, fun _ _ => rfl⟩
  | cons step steps ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons, GatesOnly, List.forall_mem_cons]
    cases step with
    | gate op a b result =>
      obtain ⟨M, cost, circuit, run⟩ := ih (extend (fun () => result) (fun _ => none) (some ∘ σ))
      refine ⟨.gate op (σ a) (σ b) M, ?_, fun h => circuit h.2, fun x m => ?_⟩
      · simp only [Program.cost, Step.cost]; omega
      · rw [Program.run, run, comp_extend]; rfl
    | @load memory address n word =>
      obtain ⟨M, cost, -, run⟩ := ih (extend word inl (inr ∘ σ))
      refine ⟨.load memory (address.map σ) n M, ?_, by simp, fun x m => ?_⟩
      · simp only [Program.cost, Step.cost, List.length_map]; omega
      · rw [Program.run, run, comp_extend, List.map_map]; rfl
    | store memory address word =>
      obtain ⟨M, cost, -, run⟩ := ih σ
      refine ⟨.store memory (address.map σ) (word.map σ) M, ?_, by simp, fun x m => ?_⟩
      · simp only [Program.cost, Step.cost, List.length_map]; omega
      · simp only [Program.run, run, List.map_map, Step.run, update_memory]
    | ask k => exact k.elim

/-- The input bits of `E` may be read from any wires `σ`. The wire `i` serves to make a zero. -/
theorem to_program (E : ClassicalProgram noQueries In Out) (σ : In → ι) (i : ι) :
    ∃ M : Program Empty Empty Out ι, M.cost 1 ≤ E.cost + 1 ∧ (GatesOnly E.steps → IsCircuit M) ∧
      ∀ x, M.run id x (fun _ => []) = E.eval (x ∘ σ) := by
  obtain ⟨M, cost, circuit, run⟩ := steps_to_program E.output E.steps (some ∘ σ ⧺ fun _ => none)
  refine ⟨.gate (fun _ _ => 0) i i M, Nat.succ_le_succ cost, circuit, fun x => ?_⟩
  rw [Program.run, run, Sum.comp_elim]
  rfl

theorem run_circuit {D R : Type} (H : Bits D → Bits R) {M : Program D R Out ι} (h : IsCircuit M)
    (x : Bits ι) (m m' : Memory) : M.run H x m = M.run H x m' := by
  induction M with
  | out => rfl
  | gate _ _ _ _ ih => exact ih h _
  | hash _ _ ih => exact ih h _
  | load | store => exact h.elim

theorem circuit_to_program (C : Circuit In Out) (σ : In → ι) (i : ι) :
    ∃ M : Program Empty Empty Out ι, M.cost 1 ≤ C.cost + 1 ∧ IsCircuit M ∧
      ∀ x m, M.run id x m = C.eval (x ∘ σ) :=
  have ⟨M, cost, circuit, run⟩ := to_program C.toClassicalProgram σ i
  ⟨M, cost, circuit C.gates_only, fun x m => (run_circuit id (circuit C.gates_only) x m _).trans
    (run x)⟩

/-- Step number `n` writes on the wires `(n, _)`, which have not been used before. -/
theorem program_to_steps (M : Program Empty Empty Out ι) (n : ℕ)
    (σ : ι → In ⊕ ℕ × ℕ) (unused : ∀ i t j, σ i = inr (t, j) → t < n) :
    ∃ (steps : List (Step noQueries (In ⊕ ℕ × ℕ))) (output : Out → In ⊕ ℕ × ℕ),
    (IsCircuit M → GatesOnly steps) ∧ (steps.map Step.cost).sum ≤ M.cost 1 ∧ ∀ s : State _,
    (steps.foldl (Step.run fun _ => id) s).wires ∘ output = M.run id (s.wires ∘ σ) s.memory := by
  induction M generalizing n with
  | out τ => exact ⟨[], σ ∘ τ, fun _ => nofun, Nat.le_refl _, fun _ => rfl⟩
  | gate op a b M ih =>
    obtain ⟨steps, output, gates, cost, run⟩ := ih (n + 1) (·.elim (inr (n, 0)) σ) (by
      rintro (_ | i) t j h
      · cases h; omega
      · exact Nat.lt_succ_of_lt (unused i t j h))
    refine ⟨.gate op (σ a) (σ b) (inr (n, 0)) :: steps, output,
      fun h => List.forall_mem_cons.2 ⟨⟨_, _, _, _, rfl⟩, gates h⟩, ?_, fun s => ?_⟩
    · simp only [List.map_cons, List.sum_cons, Program.cost, Step.cost]; omega
    · refine (run _).trans (congrArg (M.run id · s.memory) (funext fun i => ?_))
      cases i with
      | none =>
        have inj : Injective fun _ : Unit => (inr (n, 0) : In ⊕ ℕ × ℕ) := fun _ _ _ => rfl
        exact inj.extend_apply (fun _ => op (s.wires (σ a)) (s.wires (σ b))) s.wires ()
      | some i =>
        exact extend_apply' (f := fun _ : Unit => inr (n, 0)) (fun _ => op (s.wires (σ a))
          (s.wires (σ b))) s.wires (σ i) fun ⟨_, h⟩ => Nat.lt_irrefl n (unused i n 0 h.symm)
  | load memory address width M ih =>
    let word (j : Fin width) : In ⊕ ℕ × ℕ := inr (n, j)
    obtain ⟨steps, output, gates, cost, run⟩ := ih (n + 1) (word ⧺ σ) (by
      rintro (i | i) t j h
      · cases h; omega
      · exact Nat.lt_succ_of_lt (unused i t j h))
    refine ⟨.load memory (address.map σ) word :: steps, output, False.elim, ?_, fun s => ?_⟩
    · simp only [List.map_cons, List.sum_cons, Program.cost, Step.cost, List.length_map]; omega
    · refine (run _).trans (congrArg (M.run id · s.memory) (funext fun i => ?_))
      cases i with
      | inl j =>
        have inj : Injective word := fun _ _ h => Fin.ext (Prod.mk.inj (inr.inj h)).2
        simp only [comp_apply, elim_inl, Step.run, State.write, inj.extend_apply, List.map_map]
      | inr i =>
        simp only [comp_apply, elim_inr, Step.run, State.write]
        exact extend_apply' (f := word) _ _ (σ i) fun ⟨j, h⟩ =>
          Nat.lt_irrefl n (unused i n j h.symm)
  | store memory address word M ih =>
    obtain ⟨steps, output, gates, cost, run⟩ := ih n σ unused
    refine ⟨.store memory (address.map σ) (word.map σ) :: steps, output, False.elim, ?_,
      fun s => ?_⟩
    · simp only [List.map_cons, List.sum_cons, Program.cost, Step.cost, List.length_map]; omega
    · rw [List.foldl_cons, run]
      simp only [Program.run, Step.run, List.map_map, update_memory]
  | hash _ M ih =>
    obtain ⟨steps, output, gates, cost, run⟩ := ih n (Empty.elim ⧺ σ) (Sum.rec (·.elim) unused)
    exact ⟨steps, output, gates, Nat.le_succ_of_le cost, fun s =>
      (run s).trans (congrArg (M.run id · s.memory) (funext (Sum.rec (·.elim) fun _ => rfl)))⟩

theorem of_program (M : Program Empty Empty Out ι) (σ : ι → In) :
    ∃ E : ClassicalProgram noQueries In Out, (IsCircuit M → GatesOnly E.steps) ∧ E.cost ≤ M.cost 1 ∧
      ∀ x, E.eval x = M.run id (x ∘ σ) fun _ => [] :=
  have ⟨steps, output, gates, cost, run⟩ := program_to_steps M 0 (inl ∘ σ) fun _ _ _ h => nomatch h
  ⟨⟨ℕ × ℕ, steps, output⟩, gates, cost, fun x => run (.start x)⟩

/-- A circuit may read its inputs from other wires, and list its outputs in another order. -/
theorem rewire {D R Out' : Type} (τ : Out' → Out) {M : Program D R Out ι} (circuit : IsCircuit M)
    (σ : ι → κ) :
    ∃ N : Program D R Out' κ, IsCircuit N ∧ (∀ h, N.cost h = M.cost h) ∧
      ∀ H x m, N.run H x m = M.run H (x ∘ σ) m ∘ τ := by
  induction M generalizing κ with
  | out o => exact ⟨.out (σ ∘ o ∘ τ), trivial, fun _ => rfl, fun _ _ _ => rfl⟩
  | gate op a b M ih =>
    obtain ⟨N, isCircuit, cost, run⟩ := ih circuit (Option.map σ)
    exact ⟨.gate op (σ a) (σ b) N, isCircuit, fun h => congrArg (· + 1) (cost h), fun H x m =>
      (run H _ m).trans (congrArg (M.run H · m ∘ τ) (funext fun i => by cases i <;> rfl))⟩
  | hash q M ih =>
    obtain ⟨N, isCircuit, cost, run⟩ := ih circuit (Sum.map id σ)
    exact ⟨.hash (σ ∘ q) N, isCircuit, fun h => congrArg (· + h) (cost h), fun H x m =>
      (run H _ m).trans (congrArg (M.run H · m ∘ τ) (funext fun i => by cases i <;> rfl))⟩
  | load | store => exact circuit.elim

end ShannonKEM.KEM.Bridge
