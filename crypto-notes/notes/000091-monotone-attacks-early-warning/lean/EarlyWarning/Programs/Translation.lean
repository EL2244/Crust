import EarlyWarning.Programs.Runs

/-!
# One program inside another

To use a program as a subroutine, we rename its registers and tables, connect its input words to operands of the caller, and
replace its queries by pieces of code. This adds no steps, provided that these pieces cost no more than the queries did.
-/

noncomputable section
namespace EarlyWarning
open Words (Place write)
open scoped Classical

variable {ops : Set (ℕ → ℕ → ℕ)} {I I' : Interface} {In In' V V' ι : Type}

variable (ops I I' In In' V V') in
/-- A way to put a program inside another. -/
structure Translation where
  name : V ↪ V'
  wire : In → Operand In' V'
  ask : ∀ o, (Place (I.Query o) → Operand In' V') → (Place (I.Answer o) ↪ V) → List (Command ops I' In' V')

namespace Translation

variable (τ : Translation ops I I' In In' V V')

def operand : Operand In V → Operand In' V'
  | .const c => .const c
  | .input i => τ.wire i
  | .register v => .register (τ.name v)

def instruction : Instruction ops I In V → List (Command ops I' In' V')
  | .mulAdd m a b c d => [.instruction (.mulAdd m (τ.operand a) (τ.operand b) (τ.operand c) (τ.name d))]
  | .op f a b d => [.instruction (.op f (τ.operand a) (τ.operand b) (τ.name d))]
  | .draw m d => [.instruction (.draw m (τ.name d))]
  | .store table address entry => [.instruction (.store (τ.name table) (address.map τ.operand) (entry.map τ.operand))]
  | .load table address d => [.instruction (.load (τ.name table) (address.map τ.operand) (d.trans τ.name))]
  | .ask o query d => τ.ask o (fun p => τ.operand (query p)) d

mutual
def program : List (Command ops I In V) → List (Command ops I' In' V')
  | [] => []
  | c :: rest => command c ++ program rest

def command : Command ops I In V → List (Command ops I' In' V')
  | .instruction i => τ.instruction i
  | .ifThenElse c yes no => [.ifThenElse (τ.operand c) (program yes) (program no)]
  | .whileDo c body => [.whileDo (τ.operand c) (program body)]
end

theorem program_append (a b : List (Command ops I In V)) : τ.program (a ++ b) = τ.program a ++ τ.program b := by
  induction a <;> simp [program, *]

theorem programLength_le (ask : ∀ o query d, programLength (τ.ask o query d) ≤ 3 * (size (I.Query o) + size (I.Answer o)) + 5)
    (a : List (Command ops I In V)) : programLength (τ.program a) ≤ programLength a := by
  refine Command.rec_1 (motive_1 := fun c => programLength (τ.command c) ≤ c.length)
    (motive_2 := fun a => programLength (τ.program a) ≤ programLength a) (fun i => ?_) ?_ ?_ ?_ ?_ a
  · cases i <;> simp [command, instruction, Instruction.steps, ask]
  all_goals intros; simp only [program, command, programLength, Command.length, programLength_append]; omega

end Translation

/-- `φ` puts a state inside a larger one, under the new names `name`. -/
structure Embeds (name : V ↪ V') (φ : State V → State V') : Prop where
  register : ∀ s v, (φ s).register (name v) = s.register v
  table : ∀ s v a, (φ s).table (name v, a) = s.table (v, a)
  other_register : ∀ s s' v', (∀ v, name v ≠ v') → (φ s).register v' = (φ s').register v'
  other_table : ∀ s s' v' a, (∀ v, name v ≠ v') → (φ s).table (v', a) = (φ s').table (v', a)

namespace Embeds

variable {name : V ↪ V'} {φ : State V → State V'} (h : Embeds name φ)
include h

theorem assign (s : State V) {d : ι → V} (hd : Function.Injective d) (w : ι → ℕ) :
    (φ s).assign (fun i => name (d i)) w = φ (s.assign d w) := by
  refine State.ext (fun v' => ?_) fun ⟨v', a⟩ => ?_ <;> rcases em (∃ v, name v = v') with ⟨v, rfl⟩ | hv
  · rw [h.register]
    rcases em (∃ i, d i = v) with ⟨i, rfl⟩ | hi
    · rw [s.assign_self hd]
      exact (φ s).assign_self (name.injective.comp hd) w i
    · rw [s.assign_other _ (not_exists.1 hi), State.assign_other _ _ fun i e => hi ⟨i, name.injective e⟩, h.register]
  · rw [State.assign_other _ _ fun i e => hv ⟨_, e⟩]
    exact h.other_register _ _ _ (not_exists.1 hv)
  · simp [h.table]
  · exact h.other_table _ _ _ _ (not_exists.1 hv)

theorem set (s : State V) (d : V) (w : ℕ) : (φ s).set (name d) w = φ (s.set d w) :=
  h.assign s (d := fun _ : Unit => d) (fun _ _ _ => rfl) _

theorem store (s : State V) (table : V) (address entry : List ℕ) :
    (φ s).store (name table, address) entry = φ (s.store (table, address) entry) := by
  refine State.ext (fun v' => ?_) fun ⟨v', a⟩ => ?_ <;> rcases em (∃ v, name v = v') with ⟨v, rfl⟩ | hv
  · simp [h.register]
  · exact h.other_register _ _ _ (not_exists.1 hv)
  · simp [h.table, State.store_table]
  · rw [State.store_table, ite_eq_right fun e => hv ⟨table, (Prod.ext_iff.1 e).1.symm⟩]
    exact h.other_table _ _ _ _ (not_exists.1 hv)

end Embeds

theorem embeds_id : Embeds (.refl V) id :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ v h => (h v rfl).elim, fun _ _ v _ h => (h v rfl).elim⟩

/-- Two states side by side. -/
def State.join (s : State V) (s' : State V') : State (V ⊕ V') :=
  ⟨Sum.elim s.register s'.register, fun a => a.1.elim (fun v => s.table (v, a.2)) fun v => s'.table (v, a.2)⟩

@[simp] theorem State.join_start : (State.start : State V).join (.start : State V') = .start :=
  State.ext (by rintro (v | v) <;> rfl) (by rintro ⟨v | v, a⟩ <;> rfl)

/-- An assignment to several registers on the left and one on the right. -/
theorem State.join_assign_option (s : State V) (s' : State V') {d : ι → V} (hd : Function.Injective d) (d' : V') (w : Option ι → ℕ) :
    (s.join s').assign (fun p => p.elim (.inr d') fun i => .inl (d i)) w = (s.assign d fun i => w (some i)).join (s'.set d' (w none)) := by
  have self := (s.join s').assign_self (d := fun p : Option ι => p.elim (.inr d') fun i => .inl (d i))
    (by rintro (_ | i) (_ | j) <;> simp [hd.eq_iff]) w
  refine State.ext ?_ fun _ => rfl
  rintro (v | v)
  · rcases em (∃ i, d i = v) with ⟨i, rfl⟩ | hv
    · exact (self (some i)).trans (s.assign_self hd (fun i => w (some i)) i).symm
    · rw [State.assign_other _ _ (by rintro (_ | i) <;> simp [not_exists.1 hv])]
      exact (s.assign_other (fun i => w (some i)) (not_exists.1 hv)).symm
  · refine Eq.trans ?_ (s'.set_register d' v _).symm
    split_ifs with h
    · exact h ▸ self none
    · exact State.assign_other _ _ (by rintro (_ | i) <;> simp [Ne.symm h])

theorem embeds_left (s' : State V') : Embeds (Function.Embedding.inl : V ↪ V ⊕ V') (·.join s') :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, by rintro _ _ (v | v) h; exacts [(h v rfl).elim, rfl],
    by rintro _ _ (v | v) _ h; exacts [(h v rfl).elim, rfl]⟩

theorem embeds_right (s : State V) : Embeds (Function.Embedding.inr : V' ↪ V ⊕ V') s.join :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, by rintro _ _ (v | v) h; exacts [rfl, (h v rfl).elim],
    by rintro _ _ (v | v) _ h; exacts [rfl, (h v rfl).elim]⟩

/-- The instruction is a query. -/
def Instruction.IsQuery : Instruction ops I In V → Prop
  | .ask .. => True
  | _ => False

namespace Translation

variable {τ : Translation ops I I' In In' V V'} {φ : State V → State V'} {O : I.Oracles} {O' : I'.Oracles} {x : In → ℕ}
  {x' : In' → ℕ} (embeds : Embeds τ.name φ) (wire : ∀ s i, (τ.wire i).value x' (φ s) = x i)
include embeds wire

theorem value_operand (s : State V) (a : Operand In V) : (τ.operand a).value x' (φ s) = a.value x s := by
  cases a
  exacts [rfl, wire s _, embeds.register s _]

theorem runs_instruction {i : Instruction ops I In V} (hi : ¬i.IsQuery) (s : State V) :
    Runs O' x' (τ.instruction i) (φ s) i.steps ((i.run O x s).map φ) := by
  have value := value_operand embeds wire s
  cases i with
  | ask => exact (hi trivial).elim
  | mulAdd | op => exact (Runs.single _).congr le_rfl (by simp [Instruction.run, value, embeds.set])
  | draw m d => exact (Runs.single _).congr le_rfl (Law.map_congr _ (embeds.set s d))
  | store =>
    exact (Runs.single _).congr (by simp [Instruction.steps])
      (by simp [Instruction.run_store, Function.comp_def, value, embeds.store])
  | load table address d =>
    refine (Runs.single _).congr (by simp [Instruction.steps]) ?_
    simp only [Instruction.run, Law.map_pure, List.map_map, Function.comp_def, value, embeds.table, ← embeds.assign s d.injective]
    rfl

/-- If the code for each query has the effect of the query, then the translated program has the effect of the program. -/
theorem runs
    (ask : ∀ o query d s, Runs O' x' (τ.ask o (fun p => τ.operand (query p)) d) (φ s)
      (3 * (size (I.Query o) + size (I.Answer o)) + 5) (((Instruction.ask (ops := ops) o query d).run O x s).map φ))
    {a : List (Command ops I In V)} {s T μ} (h : Runs O x a s T μ) : Runs O' x' (τ.program a) (φ s) T (μ.map φ) := by
  induction h with
  | halt => rw [program]; exact .halt
  | @instruction i _ s _ _ _ ih =>
    have first : Runs O' x' (τ.instruction i) (φ s) i.steps ((i.run O x s).map φ) := by
      cases i with
      | ask o query d => exact ask o query d s
      | _ => exact runs_instruction embeds wire id s
    rw [program, command, add_comm]
    exact first.append_map ih
  | ifThenElse _ ih =>
    rw [program, command, List.singleton_append]
    refine .ifThenElse ?_
    rw [value_operand embeds wire]
    split_ifs at ih ⊢ <;> rwa [program_append] at ih
  | whileDo _ ih =>
    rw [program, command, List.singleton_append]
    refine .whileDo ?_
    rw [value_operand embeds wire]
    split_ifs at ih ⊢
    · rwa [program_append, program, command] at ih
    · exact ih

end Translation
end EarlyWarning
