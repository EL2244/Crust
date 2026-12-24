import EarlyWarning.Programs.Dialogues
import EarlyWarning.Programs.Translation

/-!
# A program simulates the oracles of another

Each query is replaced by code that looks it up in a table, and draws and stores an answer if it is new. This takes exactly the
steps that are charged for the query. So the simulation costs only the entries that are put into the table beforehand, and one
look at the table afterwards.
-/

noncomputable section
namespace EarlyWarning
open Words (Place write)
open scoped Classical

variable {ops : Set (ℕ → ℕ → ℕ)} {I : Interface} {In In' V : Type}

/-- A query to one of the oracles. -/
abbrev Interface.Point (I : Interface) := Σ o, I.Query o

abbrev Interface.Reply (I : Interface) (p : I.Point) := I.Answer p.1

/-! ## The dialogue of a program -/

section
variable [∀ o, Nonempty (I.Answer o)] (x : In → ℕ)

/-- Execute an instruction, and go on with `next`. -/
def Instruction.dialogue (s : State V) (next : State V → Dialogue I.Reply (State V)) :
    Instruction ops I In V → Dialogue I.Reply (State V)
  | .ask o query d => .ask ⟨o, Words.read fun p => (query p).value x s⟩ fun r => next (s.assign d (write r))
  | i => .sample (i.run (fun _ _ => Classical.ofNonempty) x s) next

theorem Instruction.dialogue_of_not_isQuery {i : Instruction ops I In V} (h : ¬i.IsQuery) (O : I.Oracles) (s next) :
    i.dialogue x s next = .sample (i.run O x s) next := by
  cases i <;> first | rfl | exact (h trivial).elim

/-- What a program does in its first `T` steps. -/
def dialogue : (T : ℕ) → List (Command ops I In V) → State V → Dialogue I.Reply (State V)
  | T + 1, .instruction i :: rest, s => i.dialogue x s (dialogue (T - (i.steps - 1)) rest)
  | T + 1, .ifThenElse c yes no :: rest, s => dialogue T (if c.value x s ≠ 0 then yes ++ rest else no ++ rest) s
  | T + 1, .whileDo c body :: rest, s => dialogue T (if c.value x s ≠ 0 then body ++ .whileDo c body :: rest else rest) s
  | _, [], s | 0, _ :: _, s => .ret s
termination_by T => T
decreasing_by all_goals omega

theorem dialogue_instruction (i : Instruction ops I In V) (T rest s) :
    dialogue x (T + i.steps) (.instruction i :: rest) s = i.dialogue x s (dialogue x T rest) := by
  obtain ⟨n, hn⟩ : ∃ n, i.steps = n + 1 := Nat.exists_eq_succ_of_ne_zero i.steps_pos.ne'
  rw [hn, ← Nat.add_assoc, dialogue, hn, Nat.add_sub_cancel, Nat.add_sub_cancel]

variable {x}

/-- The dialogue has the result of the program, and at most one query for each step. -/
theorem Runs.logged {O : ∀ p, I.Reply p} {a : List (Command ops I In V)} {s T μ} (h : Runs (fun o q => O ⟨o, q⟩) x a s T μ) :
    ((dialogue x T a s).logged O).map Prod.fst = μ ∧ ∀ r ∈ ((dialogue x T a s).logged O).support, r.2.card ≤ T := by
  induction h with
  | halt => simp [dialogue, Dialogue.logged]
  | @instruction i rest s T μ _ ih =>
    rw [dialogue_instruction]
    by_cases query : i.IsQuery
    · cases i <;> try exact query.elim
      obtain ⟨result, few⟩ := ih _ ((Law.support_pure _).symm ▸ Finset.mem_singleton_self _)
      refine ⟨result, fun r hr => ?_⟩
      obtain ⟨r', hr', rfl⟩ := Law.mem_support_map.1 hr
      exact (@Finset.card_insert_le _ (_) _ _).trans (add_le_add (few r' hr') (Instruction.steps_pos _))
    · rw [Instruction.dialogue_of_not_isQuery x query fun o q => O ⟨o, q⟩]
      refine ⟨Law.bind_congr_support (i.run _ x s) fun s' hs' => (ih s' hs').1, fun r hr => ?_⟩
      obtain ⟨s', hs', hr⟩ := Law.mem_support_bind.1 hr
      exact ((ih s' hs').2 r hr).trans (Nat.le_add_right _ _)
  | ifThenElse _ ih | whileDo _ ih =>
    rw [dialogue]
    exact ⟨ih.1, fun r hr => (ih.2 r hr).trans (Nat.le_succ _)⟩

end

/-! ## The tables of the simulation -/

/-- The registers and tables of the simulation. -/
inductive Scratch (I : Interface)
  | query (o : I.Name) (p : Place (I.Query o))
  | known
  | table (o : I.Name)
  | watched (o : I.Name) (p : Option (Place (I.Answer o)))

/-- The registers that hold a query. -/
def Scratch.queryWords (o : I.Name) : Place (I.Query o) ↪ Scratch I := ⟨.query o, fun _ _ h => by cases h; rfl⟩

def addressOf (p : I.Point) : Scratch I × List ℕ := (.table p.1, listed (write p.2))

/-- An entry is a word 1, to show that the answer is known, and the answer. -/
def entryOf {α : Type} [Words α] (a : Option α) : List ℕ := a.elim [] fun a => listed fun p : Option (Place α) => p.elim 1 (write a)

theorem listed_eq_entryOf {α : Type} [Words α] {a : α} {w : Option (Place α) → ℕ} (known : w none = 1)
    (answer : ∀ p, w (some p) = write a p) : listed w = entryOf (some a) := by
  rw [entryOf, Option.elim_some, listed_injective.eq_iff]
  funext p
  cases p
  exacts [known, answer _]

/-- A table of answers, as it lies in memory. -/
def memoryOf (τ : Table I.Reply) : Scratch I × List ℕ → List ℕ := Function.extend addressOf (fun p => entryOf (τ p)) fun _ => []

variable [∀ o, Residues (I.Query o)]

theorem addressOf_injective : Function.Injective (addressOf (I := I)) := by
  rintro ⟨o, a⟩ ⟨o', a'⟩ h
  obtain ⟨⟨⟩, words⟩ := Prod.ext_iff.1 h
  exact congrArg (Sigma.mk o) (write_injective (listed_injective words))

theorem memoryOf_addressOf (τ : Table I.Reply) (p : I.Point) : memoryOf τ (addressOf p) = entryOf (τ p) :=
  addressOf_injective.extend_apply ..

theorem store_memoryOf (registers : Scratch I → ℕ) (τ : Table I.Reply) (p : I.Point) (r : I.Reply p) :
    State.store ⟨registers, memoryOf τ⟩ (addressOf p) (entryOf (some r)) = ⟨registers, memoryOf (τ.insert p r)⟩ := by
  refine State.ext (fun _ => rfl) fun a => ?_
  rw [State.store_table]
  split_ifs with h
  · simp [h, memoryOf_addressOf, Table.insert]
  rcases em (∃ p', addressOf p' = a) with ⟨p', rfl⟩ | other
  · simp [memoryOf_addressOf, Table.insert, show p' ≠ p from fun e => h (e ▸ rfl)]
  · simp only [memoryOf, Function.extend_apply' _ _ _ other]

/-! ## The code for a query -/

variable [∀ o, Residues (I.Answer o)]

/-- The registers that receive an entry: `known`, and the program's own registers `d` for the answer. -/
def entryRegisters {ι : Type} (d : ι ↪ V) : Option ι ↪ V ⊕ Scratch I :=
  ⟨fun p => p.elim (.inr .known) fun i => .inl (d i), by rintro (_ | i) (_ | j) <;> simp⟩

/-- Look the query up. If its answer is not known, draw one and store it. -/
def answerQuery (o : I.Name) (query : Place (I.Query o) → Operand In' (V ⊕ Scratch I)) (d : Place (I.Answer o) ↪ V) :
    List (Command ops noOracles In' (V ⊕ Scratch I)) :=
  let address := listed fun p => .register (.inr (.query o p))
  let entry := listed fun p : Option (Place (I.Answer o)) => p.elim (.const 1) fun p => .register (.inl (d p))
  reduceValue query ((Scratch.queryWords o).trans .inr) ++ ([.instruction (loadFamily (.inr (.table o)) address (entryRegisters d))] ++
    [.ifThenElse (.register (.inr .known)) [] (drawValue (d.trans .inl) ++ [.instruction (.store (.inr (.table o)) address entry)])])

def simulation (wire : In → Operand In' (V ⊕ Scratch I)) : Translation ops I noOracles In In' V (V ⊕ Scratch I) :=
  ⟨.inl, wire, answerQuery⟩

theorem programLength_simulation_le (wire : In → Operand In' (V ⊕ Scratch I)) (a : List (Command ops I In V)) :
    programLength ((simulation wire).program a) ≤ programLength a :=
  Translation.programLength_le _ (fun o _ _ => by simp [simulation, answerQuery, Instruction.steps, loadFamily, size]; omega) a

variable [∀ o, Finite (I.Answer o)] [∀ o, Nonempty (I.Answer o)] {O' : noOracles.Oracles} {x' : In' → ℕ}

theorem runs_answerQuery (o : I.Name) {query : Place (I.Query o) → Operand In' (V ⊕ Scratch I)} (d : Place (I.Answer o) ↪ V)
    (s : State V) (registers : Scratch I → ℕ) (τ : Table I.Reply) {words : Place (I.Query o) → ℕ}
    (value : ∀ p s', (query p).value x' (s.join s') = words p) :
    ∃ registers', Runs (ops := ops) O' x' (answerQuery o query d) (s.join ⟨registers, memoryOf τ⟩)
      (3 * (size (I.Query o) + size (I.Answer o)) + 5) ((τ.answer ⟨o, Words.read words⟩).map fun r =>
        (s.assign d (write r)).join ⟨registers', memoryOf (τ.insert ⟨o, Words.read words⟩ r)⟩) := by
  generalize ha : (Words.read words : I.Query o) = a
  let found : Option (Place (I.Answer o)) → ℕ := entryWords (entryOf (τ ⟨o, a⟩))
  let asked : State (Scratch I) := State.assign ⟨registers, memoryOf τ⟩ (Scratch.queryWords o) (write a)
  let looked := asked.set .known (found none)
  have asked_query (p) : asked.register (.query o p) = write a p := State.assign_self _ (Scratch.queryWords o).injective _ p
  have looked_query (p) : looked.register (.query o p) = write a p := by simp [looked, State.set_register, asked_query]
  have reduce : Runs (ops := ops) O' x' (reduceValue query ((Scratch.queryWords o).trans .inr)) (s.join ⟨registers, memoryOf τ⟩)
      (size (I.Query o)) (.pure (s.join asked)) := by
    have assign := (embeds_right s).assign ⟨registers, memoryOf τ⟩ (Scratch.queryWords o).injective
    exact (runs_reduceValue _ _ _ words fun p w => (congrArg ((query p).value x') (assign w)).trans (value p _)).congr le_rfl
      (congrArg _ (ha ▸ assign _))
  have load : (loadFamily (ops := ops) (.inr (.table o)) (listed fun p => .register (.inr (.query o p))) (entryRegisters d)).run O' x'
      (s.join asked) = .pure ((s.assign d fun p => found (some p)).join looked) := by
    have entry : (s.join asked).table (.inr (.table o), listed fun p => asked.register (.query o p)) = entryOf (τ ⟨o, a⟩) := by
      simp only [asked_query]
      exact memoryOf_addressOf τ ⟨o, a⟩
    rw [run_loadFamily, map_listed]
    exact congrArg Law.pure ((congrArg (fun e => (s.join asked).assign (entryRegisters d) (entryWords e)) entry).trans
      (s.join_assign_option asked d.injective .known found))
  refine ⟨looked.register, (reduce.append_pure (((Runs.single _).congr le_rfl load).append_pure
    (Runs.ifThenElse (T := size (I.Answer o) + (size (I.Query o) + size (I.Answer o) + 2)) ?_))).mono (by simp [size]; omega)⟩
  have known : (Operand.register (.inr .known)).value x' ((s.assign d fun p => found (some p)).join looked) = found none :=
    (asked.set_register ..).trans (ite_eq_left rfl)
  rw [known, Table.answer]
  cases h : τ ⟨o, a⟩ with
  | some r =>
    have entry : found = fun p => p.elim 1 (write r) := by simp [found, h, entryOf]
    rw [ite_eq_left (by simp [entry]), Option.elim_some, Law.map_pure, Table.insert_eq_self h, entry]
    exact .halt
  | none =>
    rw [ite_eq_right (by simp [found, h, entryOf]), List.append_nil]
    refine (runs_drawValue _ _).append_map fun r _ => (Runs.single _).congr (by simp [Instruction.steps, size]; omega) ?_
    have drawn : ((s.assign d fun p => found (some p)).join looked).assign (d.trans .inl) (write r) =
        (s.assign d (write r)).join looked := by
      rw [← s.assign_assign d.injective (fun p => found (some p)) (write r)]
      exact (embeds_left looked).assign _ d.injective _
    dsimp only
    rw [drawn, Instruction.run_store, ← store_memoryOf, ← (embeds_right _).store, map_listed, map_listed]
    refine congrArg Law.pure (congrArg₂ (State.store _) (Prod.ext rfl (congrArg listed (funext looked_query))) ?_)
    exact listed_eq_entryOf rfl (s.assign_self d.injective (write r))

/-! ## The simulation -/

/-- If the program halts in time for every oracle that extends the table, then so does its simulation. A last piece of code may
read off a `result` from the program's final state and the final table. -/
theorem yields_simulation {γ : Type} {x : In → ℕ} {wire : In → Operand In' (V ⊕ Scratch I)}
    (wired : ∀ s i, (wire i).value x' s = x i) {last : List (Command ops noOracles In' (V ⊕ Scratch I))} {T' : ℕ}
    {out : State (V ⊕ Scratch I) → γ} {result : State V × Table I.Reply → γ}
    (reads : ∀ s registers τ, Yields O' x' last (s.join ⟨registers, memoryOf τ⟩) T' out (.pure (result (s, τ))))
    (T : ℕ) (a : List (Command ops I In V)) (s registers) (τ : Table I.Reply)
    (halts : ∀ O, Halts (fun o q => τ.fill O ⟨o, q⟩) x a s T) :
    Yields O' x' ((simulation wire).program a ++ last) (s.join ⟨registers, memoryOf τ⟩) (T + T') out
      (((dialogue x T a s).lazy τ).map result) := by
  induction T using Nat.strong_induction_on generalizing a s registers τ with | _ T ih =>
  have value (s') := Translation.value_operand (τ := simulation (ops := ops) wire) (embeds_left s') (fun _ => wired _) s
  obtain ⟨μ, run⟩ := halts fun _ => Classical.ofNonempty
  cases run with
  | halt =>
    rw [Translation.program, dialogue]
    exact (reads s registers τ).mono (by omega)
  | @instruction i rest _ T _ _ =>
    have next := ih T (Nat.lt_add_of_pos_right i.steps_pos) rest
    rw [Translation.program, Translation.command, dialogue_instruction, List.append_assoc, add_comm T, add_assoc]
    by_cases query : i.IsQuery
    · cases i <;> try exact query.elim
      rename_i o words d _
      obtain ⟨registers', run⟩ := runs_answerQuery (ops := ops) (O' := O') o d s registers τ fun p s' => value s' (words p)
      refine run.append_yields fun r hr => next _ _ _ fun O => ?_
      obtain ⟨O₁, same⟩ : ∃ O₁, (τ.insert _ r).fill O = τ.fill O₁ := ⟨_, Table.fill_insert hr O⟩
      have := halts O₁
      rw [← same] at this
      exact this.instruction (by simp [Instruction.run])
    · rw [Instruction.dialogue_of_not_isQuery x query fun _ _ => Classical.ofNonempty]
      refine (Translation.runs_instruction (τ := simulation wire) (embeds_left _) (fun _ => wired _) query s).append_yields
        fun s' hs' => next _ _ _ fun O => (halts O).instruction ?_
      cases i <;> first | exact hs' | exact (query trivial).elim
  | @ifThenElse c yes no rest _ T _ _ =>
    obtain ⟨ν, run, law⟩ := ih T T.lt_succ_self _ s registers τ fun O => (halts O).ifThenElse
    rw [Translation.program, Translation.command, dialogue, add_right_comm]
    refine ⟨ν, .ifThenElse ?_, law⟩
    rw [value]
    split_ifs at run ⊢ <;> simpa [Translation.program_append] using run
  | @whileDo c body rest _ T _ _ =>
    obtain ⟨ν, run, law⟩ := ih T T.lt_succ_self _ s registers τ fun O => (halts O).whileDo
    rw [Translation.program, Translation.command, dialogue, add_right_comm]
    refine ⟨ν, .whileDo ?_, law⟩
    rw [value]
    split_ifs at run ⊢ <;> simpa [Translation.program_append, Translation.program, Translation.command] using run

variable {α β γ ι : Type} [Words α] [Words β] [Words γ] [Fintype ι]

/-- The steps for one access to the table of the oracle `o`. -/
def Interface.accessSteps (I : Interface) (o : I.Name) : ℕ := size (I.Query o) + (size (I.Answer o) + 1) + 1

/-- The whole simulation. It fills the table with the answers of `box` at the given points, runs the program, and
reports whether the table has an entry at the point `watched`. -/
theorem runsIn_simulation {program : List (Command ops I (Place α) V)} (output : Place β → Operand (Place α) V) {steps : ℕ}
    (halts : ∀ O (x : α), Halts O (write x) program .start steps) {input : γ → α} (hinput : IsWiring input)
    (point : ι → I.Point) {box : γ → ∀ p, I.Reply p} (hbox : ∀ p, IsWiring fun z => box z p)
    {o : I.Name} {watched : γ → I.Query o} (hwatched : IsWiring watched) :
    RunsIn ops (fun z => ((dialogue (write (input z)) steps program .start).lazy
        (.ofOracle (Set.range point) (box z))).map fun r =>
          ((Words.read fun p => (output p).value (write (input z)) r.1 : β), (r.2 ⟨o, watched z⟩).isSome))
      (steps + programLength program + size β + (2 * (∑ i, I.accessSteps (point i).1 + I.accessSteps o) + 1) : ℕ) := by
  obtain ⟨wire, wired⟩ := hinput.exists_operands (V ⊕ Scratch I)
  obtain ⟨w, hw⟩ := hwatched.exists_operands (V ⊕ Scratch I)
  choose a ha using fun i => (IsWiring.const (α := γ) (point i).2).exists_operands (V ⊕ Scratch I)
  choose b hb using fun i => (hbox (point i)).exists_operands (V ⊕ Scratch I)
  let store (i : ι) : Instruction ops noOracles (Place γ) (V ⊕ Scratch I) :=
    .store (.inr (.table (point i).1)) (listed (a i)) (listed fun p : Option _ => p.elim (.const 1) (b i))
  let d : Option (Place (I.Answer o)) ↪ V ⊕ Scratch I := ⟨fun p => .inr (.watched o p), fun _ _ h => by cases h; rfl⟩
  let look : Instruction ops noOracles (Place γ) (V ⊕ Scratch I) := loadFamily (.inr (.table o)) (listed w) d
  have store_steps (i) : (store i).steps = I.accessSteps (point i).1 := by
    simp [store, Instruction.steps, Interface.accessSteps, size]
  have look_steps : look.steps = I.accessSteps o := by simp [look, Interface.accessSteps, size]
  let outputs : Place (β × Bool) → Operand (Place γ) (V ⊕ Scratch I) :=
    Sum.elim (fun p => (simulation (ops := ops) wire).operand (output p)) fun _ => .register (d none)
  refine ⟨_, forEach store ++ ((simulation wire).program program ++ [.instruction look]), outputs,
    ∑ i, (store i).steps + (steps + look.steps), Nat.cast_le.2 ?_, fun O' z => ?_⟩
  · have := programLength_simulation_le wire program
    simp [store_steps, look_steps]
    omega
  let τ : Table I.Reply := .ofOracle (Set.range point) (box z)
  have fills : Runs O' (write z) (forEach store) .start (∑ i, (store i).steps) (.pure (.join .start ⟨fun _ => 0, memoryOf τ⟩)) := by
    refine runs_forEach_store_all store (fun i => (.inr (.table (point i).1), listed (write (point i).2))) (fun i s => ?_)
      (by rintro (_ | _) <;> rfl) fun address other => ?_
    · have entry : (listed fun p : Option _ => (p.elim (.const 1) (b i)).value (write z) s) = memoryOf τ (addressOf (point i)) := by
        rw [memoryOf_addressOf, show τ (point i) = some (box z (point i)) from ite_eq_left ⟨i, rfl⟩]
        exact listed_eq_entryOf rfl (hb i z s)
      simp only [store, Instruction.run_store, map_listed, ha, entry]
      rfl
    · obtain ⟨v | v, address⟩ := address
      · rfl
      show memoryOf τ (v, address) = []
      rcases em (∃ p, addressOf p = (v, address)) with ⟨p, ⟨⟩⟩ | h
      · have unknown : τ p = none := ite_eq_right (by rintro ⟨i, rfl⟩; exact other i rfl)
        exact (memoryOf_addressOf τ p).trans (congrArg entryOf unknown)
      · rw [memoryOf, Function.extend_apply' _ _ _ h]
  obtain ⟨ν, run, law⟩ := yields_simulation (O' := O') (wired z) (last := [.instruction look]) (T' := look.steps)
    (out := fun s => (Words.read fun p => (outputs p).value (write z) s : β × Bool))
    (result := fun r => (Words.read fun p => (output p).value (write (input z)) r.1, (r.2 ⟨o, watched z⟩).isSome))
    (fun s registers τ => ⟨_, .single look, by
      have entry : (s.join ⟨registers, memoryOf τ⟩).table (.inr (.table o), listed (write (watched z))) = entryOf (τ ⟨o, watched z⟩) :=
        memoryOf_addressOf τ ⟨o, watched z⟩
      simp only [look, run_loadFamily, map_listed, hw, entry]
      refine congrArg Law.pure (Prod.ext (congrArg Words.read (funext fun p => ?_)) ?_)
      · exact (congrArg ((outputs (Sum.inl p)).value (write z))
          ((embeds_right s).assign ⟨registers, memoryOf τ⟩ (d := Scratch.watched o) (fun _ _ h => by cases h; rfl) _)).trans
          (Translation.value_operand (τ := simulation (ops := ops) wire) (embeds_left _) (fun _ => wired z _) s _)
      · refine (congrArg (fun n => decide (n % 2 = 1)) (State.assign_self _ d.injective _ none)).trans ?_
        cases τ ⟨o, watched z⟩ <;> simp [entryOf]⟩)
    steps program .start (fun _ => 0) τ fun _ => halts _ _
  exact ⟨ν, fills.append_pure run, law.symm⟩

end EarlyWarning
