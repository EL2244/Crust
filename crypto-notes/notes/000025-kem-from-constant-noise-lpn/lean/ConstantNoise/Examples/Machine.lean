import ConstantNoise.Programming.Execution

/-!
# Checks on the machine

A strategy cannot do anything that its program does not (`behaviour_is_determined`). Conversely, only the cost limits
the programs: every finite tree of queries is the behaviour of one (`every_tree_has_a_program`).
-/

noncomputable section
namespace ConstantNoise.Examples
variable {Q Name : Type} {oracles : Name → Oracle Q} {program code code' : List (Instruction Name)} {M M' T T' start : ℕ}
  {stack stack' : List ℕ} {m : Memory} {A A' : Strategy Q}

/-- A program has only one behaviour. -/
theorem behaviour_is_determined (h : Runs oracles program M stack m T A) (h' : Runs oracles program M' stack m T' A') :
    A = A' := by
  induction h generalizing T' A' with
  | halt => cases h'; rfl
  | @step _ _ _ _ _ next _ text _ ih =>
    cases h' with
    | step _ text' rest =>
      obtain rfl := Option.some.inj (text.symm.trans text')
      rw [funext (f := next) fun x => ih x (rest x)]

/-! ## Time, memory and text -/

theorem below_mono (h : MemoryBelow M stack m) (le : M + stack'.length ≤ M' + stack.length) : MemoryBelow M' stack' m :=
  h.imp fun _ ⟨blank, few⟩ => ⟨blank, by omega⟩

theorem below_blank : MemoryBelow 2 [0] fun _ => none := ⟨∅, fun _ _ => rfl, by simp⟩

theorem below_write (h : MemoryBelow M stack m) (p : Position) (l : ℕ) (x : Tape) :
    MemoryBelow (M + l) stack (m.write p l x) := by
  classical
  obtain ⟨used, blank, few⟩ := h
  obtain ⟨touched, short, same⟩ := m.write_touches p l x
  refine ⟨used ∪ touched, fun q hq => ?_, by have := Finset.card_union_le used touched; omega⟩
  rw [Finset.mem_union, not_or] at hq
  rw [same q hq.2, blank q hq.1]

theorem runs_mono (h : Runs oracles program M stack m T A) (memory : M ≤ M') (time : T ≤ T') :
    Runs oracles program M' stack m T' A := by
  induction h generalizing T' with
  | halt below => exact .halt (below_mono below (by omega))
  | @step _ _ _ _ i _ below text _ ih =>
    rw [show T' = i.cost oracles + (T' - i.cost oracles) by omega]
    exact .step (below_mono below (by omega)) text fun x => ih x (by omega)

theorem text_append (h : code ++ code' <+: program.drop start) :
    code <+: program.drop start ∧ code' <+: program.drop (start + code.length) := by
  obtain ⟨after, e⟩ := h
  rw [← List.drop_drop, ← e, List.append_assoc, List.drop_left]
  exact ⟨List.prefix_append _ _, List.prefix_append _ _⟩

theorem text_cons {i : Instruction Name} (h : i :: code <+: program.drop start) :
    program[start]? = some i ∧ code <+: program.drop (start + 1) :=
  ⟨h.elim fun _ e => by rw [← List.head?_drop, ← e]; rfl, (text_append (code := [i]) h).2⟩

/-! ## Programming without regard to the cost -/

/-- Some code, wherever it is placed, behaves as `A` on every memory `m` with `spec m A`. -/
def Programmable (oracles : Name → Oracle Q) (spec : Memory → Strategy Q → Prop) : Prop :=
  ∀ start, ∃ (code : List (Instruction Name)) (T : ℕ), ∀ program : List _, code <+: program.drop start →
    ∀ m A M, spec m A → MemoryBelow M [start] m → Runs oracles program (M + T) [start] m T A

namespace Programmable
variable {spec spec' : Memory → Strategy Q → Prop}

theorem mono (h : Programmable oracles spec) (le : ∀ m A, spec' m A → spec m A) : Programmable oracles spec' := fun start =>
  let ⟨code, T, runs⟩ := h start
  ⟨code, T, fun program text m A M ok => runs program text m A M (le m A ok)⟩

theorem halt : Programmable oracles fun m A => A = .output (m.read outputArray) := fun start => by
  refine ⟨[.ret], 1, ?_⟩
  rintro program text m _ M rfl below
  exact Runs.step (i := .ret) (T := 0) (next := fun _ => .output (m.read outputArray)) (below_mono below (by omega))
    (text_cons text).1 fun _ => .halt (below_mono below (by simp; omega))

/-- An instruction that writes to the memory and goes on to the next line. -/
theorem instruction (h : Programmable oracles spec) (i : Instruction Name) (p : Position) (l : ℕ) (y : Tape → Tape)
    (straight : ∀ m line, i.nextLines m line = [line + 1]) (writes : ∀ m x, i.effect oracles m x = m.write p l (y x)) :
    Programmable oracles fun m A => ∃ next, A = i.behaviour oracles m next ∧ ∀ x, spec (m.write p l (y x)) (next x) := by
  intro start
  obtain ⟨code, T, runs⟩ := h (start + 1)
  refine ⟨i :: code, i.cost oracles + T + l, ?_⟩
  rintro program text m _ M ⟨next, rfl, ok⟩ below
  obtain ⟨first, rest⟩ := text_cons text
  refine runs_mono (M := M + l + T) (Runs.step (T := T) (below_mono below (by omega)) first fun x => ?_) (by omega) (by omega)
  rw [straight, writes]
  exact runs program rest _ _ _ (ok x) (below_write below p l (y x))

/-- Branch on bit `j` of the array `z`. -/
theorem branch {spec : F2 → Memory → Strategy Q → Prop} (h : ∀ b, Programmable oracles (spec b)) (z j : ℕ) :
    Programmable oracles fun m => spec (m.read ⟨z, [], 0⟩ j) m := fun start => by
  obtain ⟨no, T, runs⟩ := h 0 (start + 1)
  obtain ⟨yes, T', runs'⟩ := h 1 (start + 1 + no.length)
  refine ⟨.jumpIf (.fixed z j) (start + 1 + no.length) :: (no ++ yes), 1 + (T + T'), fun program text m A M ok below => ?_⟩
  obtain ⟨first, rest⟩ := text_cons text
  refine Runs.step (T := T + T') (next := fun _ => A) (below_mono below (by omega)) first fun _ => ?_
  have read : m.read ((Operand.fixed z j).position m) 0 = m.read ⟨z, [], 0⟩ j := by simp [Memory.read, Operand.position]
  simp only [Instruction.nextLines, Instruction.effect, read] at ok ⊢
  rcases (by decide : ∀ b : F2, b = 0 ∨ b = 1) (m.read ⟨z, [], 0⟩ j) with e | e <;> rw [e] at ok ⊢
  · exact runs_mono (runs program (text_append rest).1 m A M ok below) (by omega) (by omega)
  · exact runs_mono (runs' program (text_append rest).2 m A M ok below) (by omega) (by omega)

/-- Branch on the first `l` bits of the array `z`. -/
theorem read {l : ℕ} {spec : Str l → Memory → Strategy Q → Prop} (h : ∀ x, Programmable oracles (spec x)) (z : ℕ) :
    Programmable oracles fun m => spec ((m.read ⟨z, [], 0⟩).take l) m := by
  induction l with
  | zero => exact (h 0).mono fun m A ok => by rwa [Subsingleton.elim 0 ((m.read ⟨z, [], 0⟩).take 0)]
  | succ l ih =>
    refine (ih fun x => branch (fun b => h (Fin.snoc x b)) z l).mono fun m A ok => ?_
    rwa [← Fin.snoc_init_self ((m.read ⟨z, [], 0⟩).take (l + 1))] at ok

/-- Write a constant to the array `z`. -/
theorem write (h : Programmable oracles spec) (z l : ℕ) (s : Tape) :
    Programmable oracles fun m => spec (m.write ⟨z, [], 0⟩ l s) := by
  induction l generalizing spec with
  | zero => exact h.mono fun m A ok => by rwa [show m.write ⟨z, [], 0⟩ 0 s = m from funext fun _ => ite_eq_right (by simp)] at ok
  | succ l ih =>
    have last := h.instruction (.compute (fun _ _ => s l) 1 (.fixed z l) (.fixed z l) (.fixed z l)) ⟨z, [], l⟩ 1
      (fun _ _ => s l) (fun _ _ => rfl) fun _ _ => rfl
    refine (ih last).mono fun m A ok => ⟨fun _ => A, rfl, fun _ => ?_⟩
    have both : (m.write ⟨z, [], 0⟩ l s).write ⟨z, [], l⟩ 1 (fun _ => s l) = m.write ⟨z, [], 0⟩ (l + 1) s := by
      funext p
      simp only [Memory.write]
      grind
    rwa [both]

end Programmable

/-! ## Trees of queries -/

/-- A finite tree with a bit at each leaf. Each query can be put to one of the oracles by writing a value `b` to the query
array, and the tree branches only on the bits of the answer. -/
inductive IsTree (oracles : Name → Oracle Q) : Strategy Q → Prop
  | output (b : F2) : IsTree oracles (.output (tape b))
  | ask {β : Type} [Format β] [LawfulFormat β] {q : Q} {next : Tape → Strategy Q} (name : Name) (b : β) :
      (∀ s, ofBits s = b → (oracles name).query s = q) → (∀ x, next x = next (tape (x.take (oracles name).answerLength))) →
      (∀ x, IsTree oracles (next x)) → IsTree oracles (.ask q next)

theorem read_write {z l i : ℕ} {s : Tape} (h : i < l) : (m.write ⟨z, [], 0⟩ l s).read ⟨z, [], 0⟩ i = s i := by
  simp [Memory.read, Memory.write, h]

theorem read_write_of_ne {p q : Position} {l : ℕ} {s : Tape} (h : q.space ≠ p.space) : (m.write p l s).read q = m.read q := by
  funext i
  simp [Memory.read, Memory.write, h]

theorem IsTree.programmable (h : IsTree oracles A) : Programmable oracles fun m A' => m.read outputArray = 0 ∧ A' = A := by
  induction h with
  | output b =>
    refine (Programmable.halt.write 3 1 (tape b)).mono ?_
    rintro m _ ⟨blank, rfl⟩
    refine congrArg _ (funext fun i => ?_)
    cases i with
    | zero => exact (read_write Nat.one_pos).symm
    | succ i =>
      rw [tape_of_le b (Nat.le_add_left 1 i)]
      simpa [Memory.read, Memory.write, outputArray] using (congrFun blank (i + 1)).symm
  | @ask β _ _ q next name b asks depends _ ih =>
    have answered := Programmable.read (fun x : Str (oracles name).answerLength => ih (tape x)) 2
    have asked := answered.instruction (.query name) answerArray (oracles name).answerLength id (fun _ _ => rfl) fun _ _ => rfl
    refine (asked.write 1 (bitLength β) (tape b)).mono ?_
    rintro m _ ⟨blank, rfl⟩
    refine ⟨next, ?_, fun x => ⟨?_, ?_⟩⟩
    · exact congrArg (Strategy.ask · next) (asks _ ((ofBits_eq_iff _ _).2 fun _ => read_write)).symm
    · rw [read_write_of_ne (by decide), read_write_of_ne (by decide), blank]
    · rw [depends x]
      exact congrArg (fun y : Str _ => next (tape y)) (funext fun i => (read_write i.2).symm)

/-- One program follows the given tree for each input. -/
theorem every_tree_has_a_program {α : Type} [Format α] [LawfulFormat α] {A : α → Strategy Q} (h : ∀ a, IsTree oracles (A a)) :
    ∃ T M : ℕ, HasProgram oracles A T M := by
  obtain ⟨code, T, runs⟩ := Programmable.read (fun x : Str (bitLength α) => (h (reread x)).programmable) 0 0
  refine ⟨_, 2 + bitLength α + T, code, T, le_rfl, fun a => ?_⟩
  refine runs code (List.prefix_refl _) _ _ _ ⟨read_write_of_ne (by decide), congrArg A ?_⟩ (below_write below_blank _ _ _)
  refine ((ofBits_eq_iff _ _).2 fun i hi => ?_).symm
  rw [tape_take, ite_eq_left hi]
  exact read_write hi

end ConstantNoise.Examples
