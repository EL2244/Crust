import RamLinearTime.Programming.Loops
import RamLinearTime.Programming.RegisterMachine

/-!
# An addition RAM whose numbers are capped

A word RAM follows an addition RAM step by step as long as the numbers stay below a bound `B`. If they do not, it gives up and rejects.
So it accepts only if the addition RAM does, and it misses no bounded computation.
-/

namespace RamLinearTime.Capped

open AdditionRAM

def pointer : Instr → ℕ
  | .load _ a | .store a _ => a
  | _ => 0

def target : Instr → ℕ
  | .const d _ | .add d _ _ | .load d _ | .guess d => d
  | _ => 0

/-- The number that an instruction writes to its target, if the guess is `g` and its cell holds `v`. -/
def written (g : ℕ) (reg : ℕ → ℕ) (v : ℕ) : Instr → ℕ
  | .const _ c => c
  | .add _ a b => reg a + reg b
  | .load .. => v
  | .guess _ => g
  | _ => reg 0

def operands (p : Program) : Operands := ⟨p.length, fun k => pointer (p.getD k .reject), fun k => target (p.getD k .reject)⟩

def machine (p : Program) (B : ℕ) (x : Input) (g : ℕ → ℕ) : RegisterMachine (operands p) where
  reg₀ r := if r = 0 then x.length else 0
  mem₀ i := x.entries.getD i 0
  store k reg v := match p.getD k .reject with
    | .store _ b => reg b
    | _ => v
  value k i reg v := min (written (g i) reg v (p.getD k .reject)) (B + 1)
  jump k reg u := if B < u then p.length else match p.getD k .reject with
    | .branch a b target => if reg a = reg b then target else k + 1
    | .accept | .reject => k
    | _ => k + 1

/-- All positions past the end of the program are the same. -/
def view (p : Program) (c : Config) : Config := { c with pc := min c.pc p.length }

variable {p : Program} {B : ℕ} {x : Input} {g : ℕ → ℕ}

theorem fetch_of_le {c : Config} (le : p.length ≤ c.pc) : p.fetch c = .reject := by simp [Program.fetch, le]

theorem fetch_view (c : Config) : p.fetch (view p c) = p.fetch c := by
  simp only [Program.fetch, view]
  grind

theorem machine_below (le : x.length ≤ B) : (machine p B x g).Below (B + 2) := by
  refine ⟨fun j => ?_, fun k i reg v small lt => ⟨Nat.lt_succ_of_le (min_le_right ..), ?_⟩⟩ <;> simp only [machine]
  · have (lt : j < x.length) := x.small _ (List.getElem_mem lt)
    grind
  · split
    exacts [small _, lt]

/-- In one step, the machine either follows or sees a number above `B` and gives up. -/
theorem step_view (i : ℕ) (c : Config) : (machine p B x g).step i (view p c) = view p ((p.fetch c).exec (g i) c) ∨
    ((machine p B x g).step i (view p c)).pc = p.length ∧ ∃ d, B < ((p.fetch c).exec (g i) c).reg d := by
  have current : p.getD (min c.pc p.length) .reject = p.fetch c := fetch_view c
  have inside : p.fetch c ≠ .reject → min c.pc p.length = c.pc := fun ne => min_eq_left (not_le.1 (mt fetch_of_le ne)).le
  simp only [RegisterMachine.step, machine, operands, view, current]
  generalize p.fetch c = instr at inside
  rcases Nat.lt_or_ge B (written (g i) c.reg (c.mem (c.reg (pointer instr))) instr) with lt | le
  · refine .inr ⟨by simp [lt], target instr, lt.trans_eq ?_⟩
    cases instr <;> simp [written, pointer, target, Instr.exec, Config.assign]
  · left
    rw [min_eq_left (Nat.le_succ_of_le le), ite_eq_right (not_lt.2 le)]
    cases instr <;> simp [written, pointer, target, Instr.exec, Config.assign, inside]

theorem run_view (t : ℕ) : (machine p B x g).run t = view p (p.run x g t) ∨
    ((machine p B x g).run t).pc = p.length ∧ ∃ i d, B < (p.run x g i).reg d := by
  induction t with
  | zero => exact .inl (by simp [RegisterMachine.run, Program.run, view, machine])
  | succ t ih =>
    rw [RegisterMachine.run]
    rcases ih with follows | ⟨stopped, overflow⟩
    · exact follows ▸ (step_view t _).imp_right (.imp_right fun h => ⟨t + 1, h⟩)
    · generalize (machine p B x g).run t = c at stopped
      exact .inr ⟨by simp [RegisterMachine.step, machine, operands, stopped], overflow⟩

theorem machine_steps {α : Type} {C : ConstTime α} {B : α → ℕ} {x : α → Input} {g : α → ℕ → ℕ} (hB : C.Num B)
    (hx : C.List fun a => (x a).entries) (hg : C.Array g) : C.Steps fun a => (machine p (B a) (x a) (g a)).automaton (B a + 2) := by
  refine RegisterMachine.steps (by const_time) (by simp only [machine]; const_time) hx.getD fun k i v reg hi hv hreg => ?_
  simp only [machine]
  cases p.getD k .reject <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp only [written] <;> const_time

/-- **A word RAM simulates `K n` steps of an addition RAM in time `O(n)`.** It knows whether the resulting configuration `c` accepts and
what its output is. -/
theorem exists_config (p : Program) (K : ℕ) {α : Type} {input : α → List ℕ} (x : α → Input) (g : α → ℕ → ℕ)
    (hx : Listed input (fun a => (x a).length) fun a => (x a).entries) (hg : (within input fun a => (x a).length).Array fun q => g q.1) :
    ∃ c : α → Config, (Decided input (fun a => (x a).length) fun a => p.fetch (c a) = .accept) ∧
      (Listed input (fun a => (x a).length) fun a => (c a).output) ∧ (∀ a, p.fetch (c a) = .accept → p.Accepts (x a) (g a)) ∧
      ∀ a, p.Bounded K (x a) (g a) → c a = view p (p.run (x a) (g a) (K * (x a).length)) := by
  classical
  let B (a : α) := K * (x a).length + (x a).length
  let M (a : α) := machine p (B a) (x a) (g a)
  have hB : Computed input (fun a => (x a).length) B := by simp only [B]; const_time
  obtain ⟨state, memory⟩ := computed_run (A := fun a => (M a).automaton (B a + 2)) (τ := fun a => K * (x a).length)
    (machine_steps hB hx hg) ((hB.add (ConstTime.const _ 2)).pow _) (fun a => RegisterMachine.automaton_below (Nat.le_add_left 2 (B a)))
    (by const_time) ⟨K, fun _ => Nat.mul_le_mul_left K (Nat.le_succ _)⟩
  have unpack (a) := (M a).unpack_run (machine_below (Nat.le_add_left ..))
  refine ⟨fun a => (M a).run (K * (x a).length), ?_, ?_, fun a accepts => ?_, fun a bounded => ?_⟩
  · simp only [← unpack]
    refine ⟨_, (state.mod (ConstTime.const _ (p.length + 1))).cases (F := fun _ k => if p.getD k .reject = .accept then 1 else 0)
      (p.length + 1) (fun _ _ => ConstTime.const _ _) state, fun q => ?_⟩
    rw [ite_eq_left (Nat.mod_lt _ p.length.succ_pos), ne_eq, ite_eq_right_iff, Classical.not_imp]
    exact (and_iff_left one_ne_zero).symm
  · simp only [← unpack]
    have start (a j) : (M a).reg₀ 0 = (x a).length ∧ (M a).mem₀ j = (x a).entries.getD j 0 := ⟨rfl, rfl⟩
    simp only [Config.output, RegisterMachine.unpack, RegisterMachine.register, RegisterMachine.content, (start _ 0).1, (start _ _).2]
    const_time
  · rcases run_view (p := p) (B := B a) (x := x a) (g := g a) (K * (x a).length) with follows | ⟨stopped, -⟩
    · exact ⟨_, (fetch_view _).symm.trans ((congrArg p.fetch follows).symm.trans accepts)⟩
    · cases (fetch_of_le stopped.ge).symm.trans accepts
  · exact (run_view _).resolve_right fun ⟨_, i, d, lt⟩ => not_le.2 lt ((bounded.2 i d).1.trans (Nat.le_add_right ..))

end RamLinearTime.Capped
