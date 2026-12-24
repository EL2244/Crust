import EarlyWarning.Programs.Translation

/-!
# Routines

A routine is a program whose output words are in range, so that they can be passed to the next routine as they are. This file
has the few facts about routines that are proved by writing programs. All other running times follow from them.
-/

noncomputable section
namespace EarlyWarning
open Words (Place write)
open scoped Classical

variable {ops : Set (ℕ → ℕ → ℕ)} {I : Interface} {α β γ ι : Type} [Words α] [Words β] [Words γ] {T T' : ℝ}

variable (ops I) in
/-- Some program computes exactly the words of `f O x`, and its steps plus its length are at most `T`. -/
def Routine (f : I.Oracles → α → Law β) (T : ℝ) : Prop :=
  ∃ (V : Type) (program : List (Command ops I (Place α) V)) (output : Place β → Operand (Place α) V) (steps : ℕ),
    (steps + programLength program : ℕ) ≤ T ∧
    ∀ O x, ∃ μ, Runs O (write x) program .start steps μ ∧ (μ.map fun s p => (output p).value (write x) s) = (f O x).map write

/-- The translation that keeps the queries. -/
def Translation.rename {In In' V V' : Type} (name : V ↪ V') (wire : In → Operand In' V') : Translation ops I I In In' V V' :=
  ⟨name, wire, fun o query d => [.instruction (.ask o query (d.trans name))]⟩

theorem programLength_rename_le {In In' V V' : Type} (name : V ↪ V') (wire : In → Operand In' V')
    (a : List (Command ops I In V)) : programLength ((Translation.rename name wire).program a) ≤ programLength a :=
  Translation.programLength_le _ (fun _ _ _ => by simp [Translation.rename, Instruction.steps]) a

theorem Runs.rename {In In' V V' : Type} {name : V ↪ V'} {wire : In → Operand In' V'} {φ} {O : I.Oracles} {x x'}
    {a : List (Command ops I In V)} {s T μ} (h : Runs O x a s T μ) (embeds : Embeds name φ)
    (wired : ∀ s i, (wire i).value x' (φ s) = x i) : Runs O x' ((Translation.rename name wire).program a) (φ s) T (μ.map φ) := by
  refine Translation.runs (τ := .rename name wire) embeds wired (fun o query d s => (Runs.single _).congr le_rfl ?_) h
  simp only [Instruction.run, Law.map_pure, Translation.value_operand (τ := .rename (ops := ops) (I := I) name wire) embeds wired,
    ← embeds.assign s d.injective]
  rfl

/-- Run a program, and then a second one with registers of its own. The second reads the input and the output words of the first. -/
theorem exists_sequence {In Mid Out V V' : Type} (first : List (Command ops I In V)) (middle : Mid → Operand In V)
    (second : List (Command ops I (In ⊕ Mid) V')) (last : Out → Operand (In ⊕ Mid) V') :
    ∃ (program : List (Command ops I In (V ⊕ V'))) (output : Out → Operand In (V ⊕ V')),
      programLength program ≤ programLength first + programLength second ∧
      ∀ O x steps steps' μ (result : (Mid → ℕ) → Law (Out → ℕ)), Runs O x first .start steps μ →
        (∀ w ∈ (μ.map fun s p => (middle p).value x s).support, ∃ ν, Runs O (Sum.elim x w) second .start steps' ν ∧
          (ν.map fun s p => (last p).value (Sum.elim x w) s) = result w) →
        ∃ ν, Runs O x program .start (steps + steps') ν ∧
          (ν.map fun s p => (output p).value x s) = (μ.map fun s p => (middle p).value x s).bind result := by
  let left : Translation ops I I In In V (V ⊕ V') := .rename .inl .input
  let right : Translation ops I I (In ⊕ Mid) In V' (V ⊕ V') := .rename .inr (Sum.elim .input fun p => left.operand (middle p))
  refine ⟨left.program first ++ right.program second, fun p => right.operand (last p), ?_, fun O x steps steps' μ result h h' => ?_⟩
  · rw [programLength_append]
    exact add_le_add (programLength_rename_le _ _ _) (programLength_rename_le _ _ _)
  have : Nonempty (State V') := ⟨.start⟩
  choose! ν runs law using h'
  have mem {s} (hs : s ∈ μ.support) := (Law.mem_support_map (f := fun s p => (middle p).value x s)).2 ⟨s, hs, rfl⟩
  have wired (s : State V) (s' : State V') : ∀ i, (right.wire i).value x (s.join s') = Sum.elim x (fun p => (middle p).value x s) i
    | .inl _ => rfl
    | .inr p => Translation.value_operand (τ := left) (embeds_left s') (fun _ _ => rfl) s _
  have start := h.rename (wire := .input) (x' := x) (embeds_left (.start : State V')) fun _ _ => rfl
  simp only [State.join_start] at start
  refine ⟨_, start.append_map fun s hs => (runs _ (mem hs)).rename (embeds_right s) (wired s), ?_⟩
  refine Law.bind_congr_support μ fun s hs => (Eq.trans ?_ (law _ (mem hs)) : Law.map _ _ = _)
  exact Law.map_congr _ fun s' => funext fun p => Translation.value_operand (τ := right) (embeds_right s) (wired s) s' _

namespace Routine

variable {f g : I.Oracles → α → Law β}

theorem mono (h : Routine ops I f T) (le : T ≤ T') : Routine ops I f T' :=
  let ⟨V, program, output, steps, cost, runs⟩ := h
  ⟨V, program, output, steps, cost.trans le, runs⟩

theorem congr (h : Routine ops I f T) (eq : ∀ O x, f O x = g O x) : Routine ops I g T := funext₂ eq ▸ h

/-- One routine after another. -/
theorem bind {g : I.Oracles → α → β → Law γ} (hf : Routine ops I f T) (hg : Routine ops I (fun O (p : α × β) => g O p.1 p.2) T') :
    Routine ops I (fun O x => (f O x).bind (g O x)) (T + T') := by
  obtain ⟨V, first, middle, steps, cost, runs⟩ := hf
  obtain ⟨V', second, last, steps', cost', runs'⟩ := hg
  obtain ⟨program, output, length, sequence⟩ := exists_sequence first middle second last
  refine ⟨V ⊕ V', program, output, steps + steps', le_trans ?_ (add_le_add cost cost'), fun O x => ?_⟩
  · rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  obtain ⟨μ, run, law⟩ := runs O x
  have : Nonempty (State V') := ⟨.start⟩
  let final w := Classical.epsilon (Runs O (Sum.elim (write x) w) second .start steps')
  have final_spec (y : β) : Runs O (write (x, y)) second .start steps' (final (write y)) :=
    Classical.epsilon_spec ((runs' O (x, y)).imp fun _ h => h.1)
  obtain ⟨ν, run, result⟩ := sequence O (write x) steps steps' μ
    (fun w => (final w).map fun s p => (last p).value (Sum.elim (write x) w) s) run fun w hw => by
      obtain ⟨y, -, rfl⟩ := Law.mem_support_map.1 (law ▸ hw)
      exact ⟨_, final_spec y, rfl⟩
  refine ⟨ν, run, ?_⟩
  rw [result, law, Law.map_bind, Law.bind_map]
  refine Law.bind_congr _ fun y => ?_
  obtain ⟨μ', run', law'⟩ := runs' O (x, y)
  rw [← law', (final_spec y).unique run']
  rfl

/-- A routine is a program, once its list of outputs is counted. -/
theorem runsWithOracles [Residues β] (h : Routine ops I f T) : RunsWithOracles ops I f (T + size β) := by
  obtain ⟨V, program, output, steps, cost, runs⟩ := h
  refine ⟨V, program, output, steps, ?_, fun O x => (runs O x).imp fun μ ⟨run, law⟩ => ⟨run, ?_⟩⟩
  · rw [Nat.cast_add]
    exact add_le_add cost le_rfl
  · simpa [read_write] using congrArg (·.map (Words.read : _ → β)) law.symm

/-- A routine that is given by a deterministic program. -/
theorem of_program {V : Type} {f : I.Oracles → α → β} (program : List (Command ops I (Place α) V))
    (output : Place β → Operand (Place α) V) {steps : ℕ} (length : programLength program ≤ steps)
    (runs : ∀ O x, ∃ s, Runs O (write x) program .start steps (.pure s) ∧ ∀ p, (output p).value (write x) s = write (f O x) p) :
    Routine ops I (fun O x => .pure (f O x)) (2 * steps) := by
  refine ⟨V, program, output, steps, by exact_mod_cast by omega, fun O x => ?_⟩
  obtain ⟨s, run, value⟩ := runs O x
  exact ⟨_, run, congrArg Law.pure (funext value)⟩

end Routine

/-- A program becomes a routine when its output words are reduced. -/
theorem RunsWithOracles.routine [Residues β] {f : I.Oracles → α → Law β} (h : RunsWithOracles ops I f T) :
    Routine ops I f (T + size β) := by
  obtain ⟨V, first, middle, steps, cost, runs⟩ := h
  obtain ⟨program, output, length, sequence⟩ := exists_sequence first middle
    (reduceValue (α := β) (fun p => .input (.inr p)) (.refl _)) .register
  refine ⟨_, program, output, steps + size β, le_trans ?_ (add_le_add cost le_rfl), fun O x => ?_⟩
  · rw [← Nat.cast_add]
    rw [programLength_reduceValue] at length
    exact Nat.cast_le.2 (by omega)
  obtain ⟨μ, run, law⟩ := runs O x
  obtain ⟨ν, run, result⟩ := sequence O (write x) steps (size β) μ (fun w => .pure (write (Words.read w : β))) run fun w _ =>
    ⟨_, runs_reduceValue _ _ _ w fun _ _ => rfl, congrArg Law.pure (funext (State.assign_self _ Function.injective_id _))⟩
  exact ⟨ν, run, by rw [result, law]; rfl⟩

/-- A routine that makes no queries can be used where there are oracles. -/
theorem Routine.of_noOracles {f : α → Law β} (h : Routine ops noOracles (fun _ => f) T) : Routine ops I (fun _ => f) T := by
  obtain ⟨V, program, output, steps, cost, runs⟩ := h
  let τ : Translation ops noOracles I (Place α) (Place α) V V := ⟨.refl _, .input, nofun⟩
  refine ⟨V, τ.program program, output, steps, le_trans (Nat.cast_le.2 ?_) cost, fun O x => ?_⟩
  · exact Nat.add_le_add_left (τ.programLength_le nofun program) _
  · exact (runs nofun x).imp fun μ h => ⟨Translation.runs (τ := τ) embeds_id (fun _ _ => rfl) nofun h.1, h.2⟩

/-! ## The basic routines -/

theorem IsWiring.routine {f : α → β} (h : IsWiring f) : Routine ops I (fun _ x => .pure (f x)) 0 := by
  obtain ⟨a, ha⟩ := h.exists_operands Unit
  simpa using Routine.of_program (ops := ops) (I := I) (f := fun _ => f) [] a le_rfl fun _ x => ⟨_, .halt, ha x _⟩

theorem routine_mulAdd (m : ℕ) [h : IsModulus m] :
    Routine ops I (fun _ (x : ZMod m × ZMod m × ZMod m) => .pure (x.1 * x.2.1 + x.2.2)) 2 := by
  have : NeZero m := ⟨h.pos.ne'⟩
  refine (Routine.of_program (V := Unit) (steps := 1)
    [.instruction (.mulAdd ⟨m, h.pos, h.le⟩ (.input (Sum.inl ())) (.input (Sum.inr (Sum.inl ()))) (.input (Sum.inr (Sum.inr ()))) ())]
    (fun _ => .register ()) (by simp [Instruction.steps]) fun O x => ⟨_, Runs.single (.mulAdd ..), fun _ => ?_⟩).mono (by norm_num)
  refine (State.set_register ..).trans ((ite_eq_left rfl).trans ?_)
  show (x.1.val * x.2.1.val + x.2.2.val) % m = (x.1 * x.2.1 + x.2.2).val
  rw [ZMod.val_add, ZMod.val_mul, Nat.mod_add_mod]

theorem routine_unif [Residues β] [Finite β] [Nonempty β] : Routine ops I (fun _ (_ : α) => unif β) (2 * size β) :=
  ⟨Place β, drawValue (α := β) (.refl _), .register, size β, by simp [two_mul], fun _ _ =>
    ⟨_, runs_drawValue _ _, Law.map_congr (unif β) fun _ => funext (State.assign_self _ Function.injective_id _)⟩⟩

theorem routine_ask (o : I.Name) [Residues (I.Query o)] :
    Routine ops I (fun O x => .pure (O o x)) (2 * (3 * (size (I.Query o) + size (I.Answer o)) + 5 : ℕ)) := by
  refine Routine.of_program [.instruction (.ask o .input (.refl _))] .register (by simp [Instruction.steps])
    fun O x => ⟨_, Runs.single (.ask ..), fun p => (State.assign_self _ Function.injective_id _ p).trans ?_⟩
  exact congrArg (fun x => write (O o x) p) (read_write x)

/-- Store the pairs `(keys x i, values x i)` in a table, and look up `key x`. The table is that of `f x`, where a missing entry is
read as zeros. -/
theorem routine_lookup [Fintype ι] [Residues β] {keys : α → ι → β} {key : α → β} (f : α → β → γ) (hkeys : IsWiring keys)
    (hvalues : IsWiring fun x i => f x (keys x i)) (hkey : IsWiring key)
    (missing : ∀ x, (∀ i, keys x i ≠ key x) → ∀ p, write (f x (key x)) p = 0) :
    Routine ops I (fun _ x => .pure (f x (key x))) (2 * ((Fintype.card ι + 1) * (size β + size γ + 1) : ℕ)) := by
  obtain ⟨a, ha⟩ := hkeys.exists_operands (Option (Place γ))
  obtain ⟨b, hb⟩ := hvalues.exists_operands (Option (Place γ))
  obtain ⟨c, hc⟩ := hkey.exists_operands (Option (Place γ))
  let store (i : ι) : Instruction ops I (Place α) (Option (Place γ)) :=
    .store none (listed fun p : Place β => a (i, p)) (listed fun p : Place γ => b (i, p))
  have steps (i) : (store i).steps = size β + size γ + 1 := by simp [store, Instruction.steps, size]
  refine Routine.of_program (forEach store ++ [.instruction (loadFamily none (listed c) .some)]) (fun p => .register (some p))
    (by simp [steps, add_mul, size]) fun O x => ?_
  have stores := runs_forEach_store (O := O) (x := write x) store .start (fun i => (none, listed (write (keys x i))))
    (fun address => listed (write (f x (Words.read (entryWords address.2))))) fun i s => by
      simp only [store, Instruction.run_store, map_listed, ha, hb, entryWords_listed, read_write]
      rfl
  refine ⟨_, (stores.append_pure (.single _)).congr (by simp [steps, add_mul, size]) (run_loadFamily ..), fun p => ?_⟩
  refine (State.assign_self _ (Option.some_injective _) _ p).trans ?_
  simp only [map_listed, hc, Prod.mk.injEq, true_and, listed_injective.eq_iff]
  split_ifs with found
  · simp only [entryWords_listed, read_write]
  · exact (missing x (fun i e => found ⟨i, by rw [e]⟩) p).symm

end EarlyWarning
