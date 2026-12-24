import RamLinearTime.Definitions
import RamLinearTime.Background.Digits
import RamLinearTime.Programming.Automaton

/-!
# From a program with registers to an automaton

Word RAMs and addition RAMs have a common shape: each line of the program accesses one cell, writes one register and chooses the next
line. Such a machine becomes an automaton when the number of the line and the registers are packed into one number. An automaton
starts at zero, so each register and each cell is kept as its difference from the initial content, modulo a bound `B`.
-/

namespace RamLinearTime

open AdditionRAM (Config)
open Function (update)

@[const_time_rule] theorem ConstTime.Num.packDigits {α : Type} {C : ConstTime α} {B : α → ℕ} {f : α → ℕ → ℕ} (R : ℕ) (hB : C.Num B)
    (hf : ∀ j, C.Num fun a => f a j) : C.Num fun a => packDigits (B a) R (f a) := by
  unfold RamLinearTime.packDigits
  induction _root_.List.range R with
  | nil => exact C.const 0
  | cons j _ ih => exact ((hf j).mod hB).add (hB.mul ih)

/-- The registers that a program names. Its lines are `0, …, length`, where the last stands for everything past the end. Line `k`
accesses the cell whose address is in the register `pointer k`, and writes the register `target k`. -/
structure Operands where
  length : ℕ
  (pointer target : ℕ → ℕ)

/-- A bound on the registers that are written. -/
def Operands.registers (p : Operands) : ℕ := (Finset.range (p.length + 1)).sup p.target + 1

theorem Operands.target_lt (p : Operands) {k : ℕ} (le : k ≤ p.length) : p.target k < p.registers :=
  Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le le)))

/-- In step `i`, with the registers `reg`, line `k` finds `v` in its cell. It leaves `store k reg v` there, writes `u = value k i reg v` to
its register, and goes to the line `jump k reg u`. -/
structure RegisterMachine (p : Operands) where
  (reg₀ mem₀ : ℕ → ℕ)
  store : (k : ℕ) → (reg : ℕ → ℕ) → (v : ℕ) → ℕ
  value : (k i : ℕ) → (reg : ℕ → ℕ) → (v : ℕ) → ℕ
  jump : (k : ℕ) → (reg : ℕ → ℕ) → (u : ℕ) → ℕ

namespace RegisterMachine

variable {p : Operands} (M : RegisterMachine p) (B : ℕ)

def step (i : ℕ) (c : Config) : Config :=
  let α := c.reg (p.pointer c.pc)
  let u := M.value c.pc i c.reg (c.mem α)
  ⟨min (M.jump c.pc c.reg u) p.length, update c.reg (p.target c.pc) u, update c.mem α (M.store c.pc c.reg (c.mem α))⟩

def run : ℕ → Config
  | 0 => ⟨0, M.reg₀, M.mem₀⟩
  | i + 1 => M.step i (run i)

/-- The machine keeps to numbers less than `B`. -/
structure Below : Prop where
  start : ∀ j, M.reg₀ j < B ∧ M.mem₀ j < B
  step : ∀ k i reg v, (∀ j, reg j < B) → v < B → M.value k i reg v < B ∧ M.store k reg v < B

/-- The register `j` in the state `s`. -/
def register (s j : ℕ) : ℕ := (s / (p.length + 1) / B ^ j % B + M.reg₀ j) % B

/-- The content of the cell `α`, if the automaton has `v` there. -/
def content (α v : ℕ) : ℕ := (v + M.mem₀ α) % B

/-- What the automaton does if it is at the line `k`. -/
def line (k : ℕ) : Automaton where
  address _ s := M.register B s (p.pointer k)
  store _ s v :=
    let α := M.register B s (p.pointer k)
    (M.store k (M.register B s) (M.content B α v) + (B - M.mem₀ α)) % B
  next i s v :=
    let reg := M.register B s
    let u := M.value k i reg (M.content B (reg (p.pointer k)) v)
    min (M.jump k reg u) p.length + (p.length + 1) * packDigits B p.registers fun j => update reg (p.target k) u j + (B - M.reg₀ j)

def automaton : Automaton where
  address i s := (M.line B (s % (p.length + 1))).address i s
  store i s := (M.line B (s % (p.length + 1))).store i s
  next i s := (M.line B (s % (p.length + 1))).next i s

/-- The configuration for which a state and a memory of the automaton stand. -/
def unpack (s : ℕ) (memory : ℕ → ℕ) : Config := ⟨s % (p.length + 1), M.register B s, fun α => M.content B α (memory α)⟩

variable {M B}

theorem automaton_below (two : 2 ≤ B) : (M.automaton B).Below (B ^ (p.length + p.registers)) := by
  have pos : 0 < B := by omega
  have digit (u : ℕ) : u % B < B ^ (p.length + p.registers) := (Nat.mod_lt _ pos).trans_le (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have state (k : ℕ) (f) : min k p.length + (p.length + 1) * packDigits B p.registers f < B ^ (p.length + p.registers) := calc
    _ < (p.length + 1) * (packDigits B p.registers f + 1) := by rw [Nat.mul_add_one]; omega
    _ ≤ B ^ p.length * B ^ p.registers := Nat.mul_le_mul (Nat.lt_pow_self two) (packDigits_lt pos ..)
    _ = _ := (pow_add ..).symm
  exact ⟨fun _ _ => digit _, fun _ _ _ => digit _, fun _ _ _ => state ..⟩

theorem reg_unwritten {j : ℕ} (le : p.registers ≤ j) (t : ℕ) : (M.run t).reg j = M.reg₀ j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have inside : (M.run t).pc ≤ p.length := by cases t; exacts [Nat.zero_le _, min_le_right ..]
    exact (Function.update_of_ne ((p.target_lt inside).trans_le le).ne' ..).trans ih

/-- **The automaton follows the machine step for step.** -/
theorem unpack_run (below : M.Below B) (t : ℕ) : M.unpack B ((M.automaton B).state t) ((M.automaton B).memory t) = M.run t := by
  have pos : 0 < B := Nat.zero_lt_of_lt (below.start 0).1
  have difference {u u₀ : ℕ} (lt : u < B) (lt₀ : u₀ < B) : ((u + (B - u₀)) % B + u₀) % B = u := by
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel lt₀.le, Nat.add_mod_right, Nat.mod_eq_of_lt lt]
  induction t with
  | zero =>
    rw [unpack, run, Config.mk.injEq]
    simp [funext_iff, register, content, Nat.mod_eq_of_lt, below.start]
  | succ i ih =>
    rw [run, ← ih, Automaton.state_succ, Automaton.memory_succ, Automaton.left, Automaton.found, Automaton.cell]
    generalize (M.automaton B).state i = s, (M.automaton B).memory i = memory at ih
    have small (j) : M.register B s j < B := Nat.mod_lt _ pos
    have new (α) := below.step (s % (p.length + 1)) i _ (M.content B α (memory α)) small (Nat.mod_lt _ pos)
    have last (k) : min k p.length < p.length + 1 := by omega
    have written := p.target_lt (Nat.le_of_lt_add_one (Nat.mod_lt s p.length.add_one_pos))
    simp only [unpack, step, automaton, line, Config.mk.injEq]
    refine ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (last _)], funext fun j => ?_, funext fun α => ?_⟩
    · rw [register, Nat.add_mul_div_left _ _ p.length.succ_pos, Nat.div_eq_of_lt (last _), Nat.zero_add, packDigits_digit pos]
      split_ifs with lt
      · exact difference (by rw [Function.update_apply]; split; exacts [(new _).1, small j]) (below.start j).1
      · rw [Function.update_of_ne (by omega), Nat.zero_add, Nat.mod_eq_of_lt (below.start j).1, ← M.reg_unwritten (not_lt.1 lt) i, ← ih]
        rfl
    · simp only [Function.update_apply]
      split_ifs with eq
      exacts [eq ▸ difference (new _).2 (below.start _).2, rfl]

/-- A step of the automaton takes constant time if each line of the machine does. -/
theorem steps {α : Type} {C : ConstTime α} {M : α → RegisterMachine p} {B : α → ℕ} (hB : C.Num B)
    (reg₀ : ∀ j, C.Num fun a => (M a).reg₀ j) (mem₀ : C.Array fun a => (M a).mem₀)
    (lines : ∀ k {i v : α → ℕ} {reg : α → ℕ → ℕ}, C.Num i → C.Num v → (∀ j, C.Num fun a => reg a j) →
      (C.Num fun a => (M a).store k (reg a) (v a)) ∧ (C.Num fun a => (M a).value k (i a) (reg a) (v a)) ∧
        C.Num fun a => (M a).jump k (reg a) (v a)) : C.Steps fun a => (M a).automaton (B a) := by
  have select {s : α → ℕ} (hs : C.Num s) (F : α → Automaton → ℕ) (h : ∀ k, C.Num fun a => F a ((M a).line (B a) k)) :
      C.Num fun a => F a ((M a).line (B a) (s a % (p.length + 1))) :=
    ((hs.mod (C.const _)).cases (F := fun a k => F a ((M a).line (B a) k)) (p.length + 1) (fun k _ => h k) hs).congr
      fun _ => (ite_eq_left (Nat.mod_lt _ p.length.succ_pos)).symm
  have reg {s : α → ℕ} (hs : C.Num s) (j : ℕ) : C.Num fun a => (M a).register (B a) (s a) j := by unfold register; const_time
  have found {s v : α → ℕ} (hs : C.Num s) (hv : C.Num v) (j : ℕ) :
      C.Num fun a => (M a).content (B a) ((M a).register (B a) (s a) j) (v a) := (hv.add (mem₀ (reg hs j))).mod hB
  refine ⟨fun i s _ hs => select hs (fun a A => A.address (i a) (s a)) fun k => reg hs _,
    fun i s v hi hs hv => select hs (fun a A => A.store (i a) (s a) (v a)) fun k => ?_,
    fun i s v hi hs hv => select hs (fun a A => A.next (i a) (s a) (v a)) fun k => ?_⟩
  · exact ((lines k hi (found hs hv _) (reg hs)).1.add (hB.sub (mem₀ (reg hs _)))).mod hB
  · have value := (lines k hi (found hs hv (p.pointer k)) (reg hs)).2.1
    have jump := (lines k hi value (reg hs)).2.2
    simp only [line, Function.update_apply]
    const_time

end RegisterMachine

end RamLinearTime
