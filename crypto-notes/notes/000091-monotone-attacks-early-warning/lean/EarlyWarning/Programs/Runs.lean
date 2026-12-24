import EarlyWarning.Programs.Words

/-!
# Runs of programs

Programs can be put one after another. Three short programs serve as building blocks: one draws a uniform value, one reduces
the words of a value, and one fills a table.
-/

noncomputable section
namespace EarlyWarning
open Words (Place write)
open Residues (modulus)
open scoped Classical

variable {ops : Set (ℕ → ℕ → ℕ)} {I : Interface} {In V ι : Type} {O : I.Oracles} {x : In → ℕ}

attribute [simp] programLength Command.length

@[simp] theorem programLength_append (a b : List (Command ops I In V)) :
    programLength (a ++ b) = programLength a + programLength b := by
  induction a <;> simp [add_assoc, *]

theorem Instruction.steps_pos (i : Instruction ops I In V) : 0 < i.steps := by
  cases i <;> simp [Instruction.steps]

/-! ## States -/

namespace State

theorem ext {s s' : State V} (register : ∀ v, s.register v = s'.register v) (table : ∀ a, s.table a = s'.table a) : s = s' := by
  cases s; cases s'
  exact congrArg₂ State.mk (funext register) (funext table)

@[simp] theorem assign_table (s : State V) (d : ι → V) (w : ι → ℕ) : (s.assign d w).table = s.table := rfl

theorem assign_self (s : State V) {d : ι → V} (hd : Function.Injective d) (w : ι → ℕ) (i : ι) :
    (s.assign d w).register (d i) = w i := hd.extend_apply _ _ _

theorem assign_other (s : State V) {d : ι → V} (w : ι → ℕ) {v : V} (h : ∀ i, d i ≠ v) :
    (s.assign d w).register v = s.register v := Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => h i hi

theorem assign_assign (s : State V) {d : ι → V} (hd : Function.Injective d) (w w' : ι → ℕ) :
    (s.assign d w).assign d w' = s.assign d w' := by
  refine ext (fun v => ?_) fun _ => rfl
  rcases em (∃ i, d i = v) with ⟨i, rfl⟩ | hv
  · rw [assign_self _ hd, assign_self _ hd]
  · simp only [assign_other _ _ (not_exists.1 hv)]

@[simp] theorem set_table (s : State V) (d : V) (w : ℕ) : (s.set d w).table = s.table := rfl

theorem set_register (s : State V) (d v : V) (w : ℕ) : (s.set d w).register v = if v = d then w else s.register v := by
  split_ifs with h
  · exact h ▸ s.assign_self (d := fun _ : Unit => v) (fun _ _ _ => rfl) _ ()
  · exact s.assign_other _ fun _ => Ne.symm h

/-- Put an entry into a table. -/
def store (s : State V) (address : V × List ℕ) (entry : List ℕ) : State V :=
  { s with table := Function.update s.table address entry }

@[simp] theorem store_register (s : State V) (a e) : (s.store a e).register = s.register := rfl

theorem store_table (s : State V) (a b e) : (s.store a e).table b = if b = a then e else s.table b := by
  simp only [store, Function.update_apply]

end State

theorem Instruction.run_store (s : State V) (table : V) (address entry : List (Operand In V)) :
    (Instruction.store (ops := ops) table address entry).run O x s =
      .pure (s.store (table, address.map (·.value x s)) (entry.map (·.value x s))) := rfl

/-! ## Sequences -/

namespace Runs

variable {a b : List (Command ops I In V)} {s : State V} {T T' : ℕ} {μ : Law (State V)}

theorem add_steps (h : Runs O x a s T μ) (n : ℕ) : Runs O x a s (T + n) μ := by
  induction h with
  | halt => exact .halt
  | instruction _ ih => rw [add_right_comm]; exact .instruction ih
  | ifThenElse _ ih => rw [add_right_comm]; exact .ifThenElse ih
  | whileDo _ ih => rw [add_right_comm]; exact .whileDo ih

theorem mono (h : Runs O x a s T μ) (le : T ≤ T') : Runs O x a s T' μ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  exact h.add_steps n

theorem congr {ν : Law (State V)} (h : Runs O x a s T μ) (le : T ≤ T') (eq : μ = ν) : Runs O x a s T' ν := eq ▸ h.mono le

theorem append {ν : State V → Law (State V)} (h : Runs O x a s T μ) (h' : ∀ s' ∈ μ.support, Runs O x b s' T' (ν s')) :
    Runs O x (a ++ b) s (T + T') (μ.bind ν) := by
  induction h with
  | halt => exact (h' _ (by simp)).mono (by omega)
  | instruction _ ih =>
    rw [add_right_comm]
    exact .instruction fun s' hs' => ih s' hs' fun s'' hs'' => h' s'' (Law.mem_support_bind.2 ⟨s', hs', hs''⟩)
  | ifThenElse _ ih =>
    rw [add_right_comm]
    refine .ifThenElse ?_
    have := ih h'
    split_ifs at this ⊢ <;> simpa using this
  | whileDo _ ih =>
    rw [add_right_comm]
    refine .whileDo ?_
    have := ih h'
    split_ifs at this ⊢ <;> simpa using this

/-- The first program is deterministic. -/
theorem append_pure {s' : State V} (h : Runs O x a s T (.pure s')) (h' : Runs O x b s' T' μ) :
    Runs O x (a ++ b) s (T + T') μ :=
  h.append (ν := fun _ => μ) (by simpa using h')

/-- The final distribution does not depend on the bound on the number of steps. -/
theorem unique {ν : Law (State V)} (h : Runs O x a s T μ) (h' : Runs O x a s T' ν) : μ = ν := by
  induction h generalizing T' ν with
  | halt => cases h'; rfl
  | instruction _ ih =>
    cases h' with | instruction h' => exact Law.bind_congr_support _ fun s' hs' => ih s' hs' (h' s' hs')
  | ifThenElse _ ih => cases h' with | ifThenElse h' => exact ih h'
  | whileDo _ ih => cases h' with | whileDo h' => exact ih h'

/-- The first program ends in the state `state ω`, for a random `ω`. -/
theorem append_map {Ω : Type} {ρ : Law Ω} {state : Ω → State V} {ν : Ω → Law (State V)} (h : Runs O x a s T (ρ.map state))
    (h' : ∀ ω ∈ ρ.support, Runs O x b (state ω) T' (ν ω)) : Runs O x (a ++ b) s (T + T') (ρ.bind ν) := by
  have : Nonempty (State V) := ⟨s⟩
  have next (ω) (hω : ω ∈ ρ.support) := Classical.epsilon_spec (p := Runs O x b (state ω) T') ⟨_, h' ω hω⟩
  refine (h.append (ν := fun s' => Classical.epsilon (Runs O x b s' T')) fun s' hs' => ?_).congr le_rfl ?_
  · obtain ⟨ω, hω, rfl⟩ := Law.mem_support_map.1 hs'
    exact next ω hω
  · exact Law.bind_congr_support ρ fun ω hω => (next ω hω).unique (h' ω hω)

theorem single (i : Instruction ops I In V) : Runs O x [.instruction i] s i.steps (i.run O x s) :=
  (Runs.instruction (T := 0) (μ := Law.pure) fun _ _ => .halt).congr (by omega) rfl

end Runs

variable (O x) in
/-- The program halts within `T` steps. -/
def Halts (a : List (Command ops I In V)) (s : State V) (T : ℕ) : Prop := ∃ μ, Runs O x a s T μ

variable (O x) in
/-- The program halts within `T` steps, and the function `out` of its final state has the distribution `ρ`. -/
def Yields {γ : Type} (a : List (Command ops I In V)) (s : State V) (T : ℕ) (out : State V → γ) (ρ : Law γ) : Prop :=
  ∃ μ, Runs O x a s T μ ∧ μ.map out = ρ

section
variable {a b rest : List (Command ops I In V)} {c : Operand In V} {s : State V} {T T' : ℕ} {γ : Type} {out : State V → γ}

theorem Halts.instruction {i : Instruction ops I In V} (h : Halts O x (.instruction i :: rest) s (T + i.steps)) {s' : State V}
    (hs' : s' ∈ (i.run O x s).support) : Halts O x rest s' T := by
  generalize e : T + i.steps = T' at h
  obtain ⟨μ, h⟩ := h
  cases h with | instruction h => exact ⟨_, Nat.add_right_cancel e ▸ h s' hs'⟩

theorem Halts.ifThenElse (h : Halts O x (.ifThenElse c a b :: rest) s (T + 1)) :
    Halts O x (if c.value x s ≠ 0 then a ++ rest else b ++ rest) s T :=
  h.imp fun | _, .ifThenElse h => h

theorem Halts.whileDo (h : Halts O x (.whileDo c a :: rest) s (T + 1)) :
    Halts O x (if c.value x s ≠ 0 then a ++ .whileDo c a :: rest else rest) s T :=
  h.imp fun | _, .whileDo h => h

theorem Yields.mono {ρ : Law γ} (h : Yields O x a s T out ρ) (le : T ≤ T') : Yields O x a s T' out ρ :=
  h.imp fun _ h => ⟨h.1.mono le, h.2⟩

theorem Runs.append_yields {Ω : Type} {ρ : Law Ω} {state : Ω → State V} {κ : Ω → Law γ} (h : Runs O x a s T (ρ.map state))
    (h' : ∀ ω ∈ ρ.support, Yields O x b (state ω) T' out (κ ω)) : Yields O x (a ++ b) s (T + T') out (ρ.bind κ) := by
  have : Nonempty (State V) := ⟨s⟩
  choose! ν runs law using h'
  exact ⟨_, h.append_map runs, Law.bind_congr_support ρ law⟩

end

/-! ## One instruction for each index -/

/-- The instructions `instruction i`, in some order. -/
def forEach [Fintype ι] (instruction : ι → Instruction ops I In V) : List (Command ops I In V) :=
  Finset.univ.toList.map fun i => .instruction (instruction i)

@[simp] theorem programLength_forEach [Fintype ι] (instruction : ι → Instruction ops I In V) :
    programLength (forEach instruction) = ∑ i, (instruction i).steps := by
  have (l : List ι) : programLength (l.map fun i => .instruction (instruction i)) = (l.map fun i => (instruction i).steps).sum := by
    induction l <;> simp [*]
  simp [forEach, this]

/-- If `after S` is the distribution of the state once the instructions in `S` are done, then the loop ends in `after univ`. -/
theorem runs_forEach [Fintype ι] {instruction : ι → Instruction ops I In V} {s : State V} (after : Finset ι → Law (State V))
    (start : after ∅ = .pure s) (step : ∀ S, ∀ i ∉ S, after (insert i S) = (after S).bind fun s' => (instruction i).run O x s') :
    Runs O x (forEach instruction) s (∑ i, (instruction i).steps) (after Finset.univ) := by
  have (l : List ι) (hl : l.Nodup) : Runs O x (l.reverse.map fun i => .instruction (instruction i)) s
      (∑ i ∈ l.toFinset, (instruction i).steps) (after l.toFinset) := by
    induction l with
    | nil => simpa [start] using Runs.halt
    | cons i l ih =>
      rw [List.nodup_cons] at hl
      rw [List.toFinset_cons, step _ _ (by simpa using hl.1), List.reverse_cons, List.map_append]
      exact ((ih hl.2).append fun _ _ => .single _).mono (by simp [hl.1, add_comm])
  simpa [forEach] using this Finset.univ.toList.reverse (List.nodup_reverse.2 (Finset.nodup_toList _))

/-- Instructions that put independent random words into distinct registers. -/
theorem runs_forEach_set [Fintype ι] {instruction : ι → Instruction ops I In V} (steps : ∀ i, (instruction i).steps = 1)
    (s : State V) (d : ι ↪ V) (ν : ι → Law ℕ)
    (run : ∀ i w, (instruction i).run O x (s.assign d w) = (ν i).map ((s.assign d w).set (d i))) :
    Runs O x (forEach instruction) s (Fintype.card ι) ((Law.pi ν).map (s.assign d)) := by
  let words (S : Finset ι) (i : ι) : Law ℕ := if i ∈ S then ν i else .pure (s.register (d i))
  refine (runs_forEach (fun S => (Law.pi (words S)).map (s.assign d)) ?_ fun S i _ => ?_).congr (by simp [steps]) (by simp [words])
  · simp only [words, Finset.notMem_empty, ite_false, Law.pi_pure, Law.map_pure]
    refine congrArg _ (State.ext (fun v => ?_) fun _ => rfl)
    by_cases hv : ∃ i, d i = v
    · obtain ⟨i, rfl⟩ := hv
      exact s.assign_self d.injective _ i
    · exact s.assign_other _ (not_exists.1 hv)
  · have : words (insert i S) = Function.update (words S) i (ν i) := funext fun j => by
      by_cases h : j = i <;> simp [words, h]
    simp only [this, Law.pi_update, Law.bind_map, Law.map_bind, run, Law.map_map]
    refine Law.bind_congr _ fun w => Law.map_congr _ fun a => State.ext (fun v => ?_) fun _ => rfl
    by_cases hv : ∃ j, d j = v
    · obtain ⟨j, rfl⟩ := hv
      simp only [State.set_register, s.assign_self d.injective, Function.update_apply, d.injective.eq_iff]
    · have hv := not_exists.1 hv
      simp only [State.set_register, s.assign_other _ hv, ite_eq_right (Ne.symm (hv i))]

variable {α : Type} [Words α] [Residues α]

/-- Draw a uniform value into the registers `d`. -/
def drawValue (d : Place α ↪ V) : List (Command ops I In V) := forEach fun p => .draw (modulus p) (d p)

@[simp] theorem programLength_drawValue (d : Place α ↪ V) : programLength (drawValue d : List (Command ops I In V)) = size α := by
  simp [drawValue, Instruction.steps, size]

theorem runs_drawValue [Finite α] [Nonempty α] (d : Place α ↪ V) (s : State V) :
    Runs (ops := ops) O x (drawValue d) s (size α) ((unif α).map fun a => s.assign d (write a)) :=
  (runs_forEach_set (fun _ => rfl) s d (fun p => (modulus p).unif) fun _ _ => rfl).congr le_rfl (by rw [pi_unif_modulus]; rfl)

/-- Read a value from the operands `a`, and write it into the registers `d`. -/
def reduceValue (a : Place α → Operand In V) (d : Place α ↪ V) : List (Command ops I In V) :=
  forEach fun p => .mulAdd (modulus p) (.const 0) (.const 0) (a p) (d p)

@[simp] theorem programLength_reduceValue (a : Place α → Operand In V) (d : Place α ↪ V) :
    programLength (reduceValue a d : List (Command ops I In V)) = size α := by
  simp [reduceValue, Instruction.steps, size]

theorem runs_reduceValue (a : Place α → Operand In V) (d : Place α ↪ V) (s : State V) (words : Place α → ℕ)
    (h : ∀ p w, (a p).value x (s.assign d w) = words p) :
    Runs (ops := ops) O x (reduceValue a d) s (size α) (.pure (s.assign d (write (Words.read words : α)))) := by
  refine (runs_forEach_set (fun _ => rfl) s d (fun p => .pure (write (Words.read words : α) p)) fun p w => ?_).congr le_rfl
    (by rw [Law.pi_pure]; rfl)
  rw [Instruction.run, h, write_read]
  simp [Operand.value]

/-! ## Tables -/

/-- A family as a list, in a fixed order. -/
def listed {X : Type} [Fintype ι] (w : ι → X) : List X := List.ofFn fun i => w ((Fintype.equivFin ι).symm i)

@[simp] theorem length_listed {X : Type} [Fintype ι] (w : ι → X) : (listed w).length = Fintype.card ι := by simp [listed]

@[simp] theorem map_listed {X Y : Type} [Fintype ι] (w : ι → X) (f : X → Y) : (listed w).map f = listed fun i => f (w i) := by
  simp [listed, Function.comp_def]

theorem listed_injective {X : Type} [Fintype ι] : Function.Injective (listed : (ι → X) → List X) := fun w w' h =>
  funext fun i => by simpa using congrFun (List.ofFn_injective h) (Fintype.equivFin ι i)

/-- Read a family of words from a table. -/
def loadFamily [Fintype ι] (table : V) (address : List (Operand In V)) (d : ι ↪ V) : Instruction ops I In V :=
  .load table address ((Fintype.equivFin ι).symm.toEmbedding.trans d)

/-- The family of words in an entry of a table. -/
def entryWords [Fintype ι] (entry : List ℕ) (i : ι) : ℕ := entry.getD (Fintype.equivFin ι i) 0

@[simp] theorem entryWords_listed [Fintype ι] (w : ι → ℕ) : entryWords (listed w) = w := funext fun i => by
  simp [entryWords, listed]

@[simp] theorem entryWords_nil [Fintype ι] : entryWords (ι := ι) [] = fun _ => 0 := rfl

@[simp] theorem steps_loadFamily [Fintype ι] (table : V) (address : List (Operand In V)) (d : ι ↪ V) :
    (loadFamily table address d : Instruction ops I In V).steps = address.length + Fintype.card ι + 1 := rfl

theorem run_loadFamily [Fintype ι] (table : V) (address : List (Operand In V)) (d : ι ↪ V) (s : State V) :
    (loadFamily (ops := ops) table address d).run O x s =
      .pure (s.assign d (entryWords (s.table (table, address.map (·.value x s))))) := by
  refine congrArg Law.pure (State.ext (fun v => ?_) fun _ => rfl)
  by_cases hv : ∃ i, d i = v
  · obtain ⟨i, rfl⟩ := hv
    obtain ⟨j, rfl⟩ := (Fintype.equivFin ι).symm.surjective i
    rw [s.assign_self d.injective, entryWords, Equiv.apply_symm_apply]
    exact s.assign_self ((Fintype.equivFin ι).symm.toEmbedding.trans d).injective _ j
  · have hv := not_exists.1 hv
    rw [s.assign_other _ hv]
    exact s.assign_other _ fun _ => hv _

/-- Instructions that store entries of the table `wanted`. -/
theorem runs_forEach_store [Fintype ι] (instruction : ι → Instruction ops I In V) (s : State V) (address : ι → V × List ℕ)
    (wanted : V × List ℕ → List ℕ) (run : ∀ i s', (instruction i).run O x s' = .pure (s'.store (address i) (wanted (address i)))) :
    Runs O x (forEach instruction) s (∑ i, (instruction i).steps)
      (.pure ⟨s.register, fun a => if ∃ i, address i = a then wanted a else s.table a⟩) := by
  refine (runs_forEach (fun S => .pure ⟨s.register, fun a => if ∃ i ∈ S, address i = a then wanted a else s.table a⟩)
    (by simp) fun S i _ => ?_).congr le_rfl (by simp)
  rw [Law.pure_bind, run]
  refine congrArg _ (State.ext (fun _ => rfl) fun a => ?_)
  rw [State.store_table]
  by_cases h : a = address i
  · simp [h]
  · simp [h, Ne.symm h]

/-- If these are all the entries that are missing, then the tables end up as wanted. -/
theorem runs_forEach_store_all [Fintype ι] (instruction : ι → Instruction ops I In V) {s wanted : State V} (address : ι → V × List ℕ)
    (run : ∀ i s', (instruction i).run O x s' = .pure (s'.store (address i) (wanted.table (address i))))
    (registers : ∀ v, s.register v = wanted.register v) (others : ∀ a, (∀ i, address i ≠ a) → wanted.table a = s.table a) :
    Runs O x (forEach instruction) s (∑ i, (instruction i).steps) (.pure wanted) :=
  (runs_forEach_store instruction s address wanted.table run).congr le_rfl
    (congrArg _ (State.ext registers fun a => ite_eq_left_iff.2 fun h => (others a (not_exists.1 h)).symm))

end EarlyWarning
