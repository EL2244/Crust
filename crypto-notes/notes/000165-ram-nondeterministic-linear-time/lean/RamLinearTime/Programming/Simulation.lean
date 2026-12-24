import RamLinearTime.Programming.RegisterMachine
import Shared.Complexity.WordRAM.Fast.Step

/-!
# A word RAM as an automaton

We describe a word RAM as a register machine on natural numbers. Its register `r` becomes the register `r + 1`, and register 0 keeps
track of the output. Arithmetic is modulo a number `W`, which need not be a power of two for a step to take constant time.
-/

namespace RamLinearTime

open Complexity.WordRAM

/-- An automaton that does what the program `p` does, step for step. It is given the number `W = 2 ^ w` of words, the input `x`, and the
guess `g i` to use if step `i` draws a word. -/
structure Simulation (p : Program) where
  automaton : (W : ℕ) → (x : List ℕ) → (g : ℕ → ℕ) → Automaton
  /-- Read from the state `s`: `v + 1` if the program has halted with the output `[v]`, and otherwise 0. -/
  answer : (W s : ℕ) → ℕ
  /-- The number of words in a state. -/
  size : ℕ
  below : ∀ W x g, (automaton W x g).Below ((W + 2) ^ size)
  deterministic : ∀ w x t v, p.Outputs w x [] [v] t ↔ answer (2 ^ w) ((automaton (2 ^ w) x fun _ => 0).state t) = v + 1
  complete : ∀ w x r t v, p.Outputs w x r [v] t →
    ∃ g : ℕ → ℕ, (∀ i, g i < 2 ^ w) ∧ (∀ i, t ≤ i → g i = 0) ∧ answer (2 ^ w) ((automaton (2 ^ w) x g).state t) = v + 1
  sound : ∀ w x g t v, answer (2 ^ w) ((automaton (2 ^ w) x g).state t) = v + 1 → ∃ r, p.Outputs w x r [v] t
  steps : ∀ {α : Type} {C : ConstTime α} {W : α → ℕ} {x : α → List ℕ} {g : α → ℕ → ℕ}, C.Num W → C.List x → C.Array g →
    C.Steps fun a => automaton (W a) (x a) (g a)
  num_answer : ∀ {α : Type} {C : ConstTime α} {W s : α → ℕ}, C.Num W → C.Num s → C.Num fun a => answer (W a) (s a)

attribute [const_time_rule] Simulation.steps Simulation.num_answer

namespace Simulation

/-- An operation on two words, before the result is reduced modulo `W`. -/
def operate (W a b : ℕ) : Op → ℕ
  | .add => a + b
  | .sub => W - b + a
  | .mul => a * b
  | .div => a / b
  | .mod => a % b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .shiftLeft => a * (W / W >>> b)
  | .shiftRight => a >>> b
  | .less => if a < b then 1 else 0

theorem operate_mod {w : ℕ} (o : Op) (a b : BitVec w) : operate (2 ^ w) a.toNat b.toNat o % 2 ^ w = (o.eval a b).toNat := by
  have word {n : ℕ} {v : BitVec w} (eq : v.toNat = n) : v.toNat = n % 2 ^ w := by rw [← eq, Nat.mod_eq_of_lt v.isLt]
  symm
  cases o
  exacts [BitVec.toNat_add .., BitVec.toNat_sub .., BitVec.toNat_mul .., word BitVec.toNat_udiv, word BitVec.toNat_umod,
    word (BitVec.toNat_and ..), word (BitVec.toNat_or ..), word (BitVec.toNat_xor ..),
    BitVec.toNat_shiftLeft.trans (shiftLeft_mod_eq ..), word (BitVec.toNat_ushiftRight ..),
    by simp only [operate, Op.eval, BitVec.lt_def]; split_ifs <;> rfl]

def operands (p : Program) : Operands where
  length := p.length
  pointer k := match p[k]? with
    | some (.load _ a) | some (.store a _) => a + 1
    | _ => 0
  target k := match p[k]? with
    | some (.const d _) | some (.op _ d _ _) | some (.load d _) | some (.input d _) | some (.length d) | some (.draw d) => d + 1
    | _ => 0

def machine (p : Program) (W : ℕ) (x : List ℕ) (g : ℕ → ℕ) : RegisterMachine (operands p) where
  reg₀ _ := 0
  mem₀ _ := 0
  store k reg v := match p[k]? with
    | some (.store _ b) => reg (b + 1)
    | _ => v
  value k i reg v := match p[k]? with
    | some (.const _ c) => c % W
    | some (.op o _ a b) => operate W (reg (a + 1)) (reg (b + 1)) o % W
    | some (.load ..) => v
    | some (.input _ a) => x.getD (reg (a + 1)) 0 % W
    | some (.length _) => x.length % W
    | some (.draw _) => g i % W
    | some (.print a) => if reg 0 = 0 then reg (a + 1) % W + 2 else 1
    | _ => reg 0
  jump k reg _ := match p[k]? with
    | some (.jumpIfZero a target) => if reg (a + 1) = 0 then target else k + 1
    | _ => k + 1

variable {p : Program} {w : ℕ} {x : List ℕ} {g : ℕ → ℕ}

theorem machine_below {W : ℕ} (pos : 0 < W) : (machine p W x g).Below (W + 2) := by
  refine ⟨by simp [machine], fun k i reg v small lt => ?_⟩
  have word (n : ℕ) : n % W < W := Nat.mod_lt n pos
  simp only [machine]
  constructor <;> repeat' split
  all_goals simp [word, Nat.lt_add_right, small, lt]

theorem machine_steps {α : Type} {C : ConstTime α} {W : α → ℕ} {x : α → List ℕ} {g : α → ℕ → ℕ} (hW : C.Num W) (hx : C.List x)
    (hg : C.Array g) : C.Steps fun a => (machine p (W a) (x a) (g a)).automaton (W a + 2) := by
  have arithmetic (o : Op) {u v : α → ℕ} (_ : C.Num u) (_ : C.Num v) : C.Num fun a => operate (W a) (u a) (v a) o := by
    cases o <;> simp only [operate] <;> const_time
  refine RegisterMachine.steps (by const_time) (fun _ => C.const 0) (fun _ _ => C.const 0) fun k i v reg hi hv hreg => ?_
  simp only [machine]
  rcases p[k]? with _ | _ | _ <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> const_time

/-! ## The register machine follows the word RAM -/

/-- What register 0 says about the output. -/
def summary : List ℕ → ℕ
  | [] => 0
  | [v] => v + 2
  | _ => 1

theorem summary_concat (l : List ℕ) (v : ℕ) : summary (l ++ [v]) = if summary l = 0 then v + 2 else 1 := by
  rcases l with _ | ⟨_, _ | _⟩ <;> rfl

def view (p : Program) (c : Config w) : AdditionRAM.Config where
  pc := min c.pc p.length
  reg | 0 => summary c.output | r + 1 => (c.reg r).toNat
  mem α := if α < 2 ^ w then (c.mem (.ofNat w α)).toNat else 0

theorem getElem?_view (c : Config w) : p[(view p c).pc]? = p[c.pc]? := by
  simp only [view]
  grind

theorem step_view {i : ℕ} {c : Config w} (guess : ∀ d, p[c.pc]? = some (.draw d) → g i % 2 ^ w = c.stream.headD 0 % 2 ^ w) :
    (machine p (2 ^ w) x g).step i (view p c) = view p (p.next x c) := by
  simp only [RegisterMachine.step, machine, operands, getElem?_view, Program.next]
  rcases current : p[c.pc]? with _ | instr
  · simp only [Function.update_eq_self]
    simp [view, List.getElem?_eq_none_iff.1 current]
  have pc : (view p c).pc = c.pc := min_eq_left (List.getElem?_eq_some_iff.1 current).1.le
  have assign (d : ℕ) {u : ℕ} {v : BitVec w} (eq : u = v.toNat) :
      ⟨min (c.pc + 1) p.length, Function.update (view p c).reg (d + 1) u, (view p c).mem⟩ = view p (c.assign d v) := by
    refine congrArg (AdditionRAM.Config.mk _ · _) (funext ?_)
    rintro (_ | r) <;> simp [view, Config.assign, Function.update_apply, apply_ite BitVec.toNat, eq]
  cases instr <;> simp only [Function.update_eq_self, pc]
  case const d _ | input d _ | length d => exact assign d (BitVec.toNat_ofNat ..).symm
  case op o d _ _ => exact assign d (operate_mod o ..)
  case load d a => exact assign d (by simp [view, (c.reg a).isLt])
  case draw d => exact assign d ((guess d current).trans (BitVec.toNat_ofNat ..).symm)
  case store a b =>
    refine congrArg (AdditionRAM.Config.mk _ _) (funext fun α => ?_)
    by_cases lt : α < 2 ^ w
    · simp [view, Instr.exec, Function.update_apply, lt, apply_ite BitVec.toNat, ← BitVec.toNat_inj, Nat.mod_eq_of_lt]
    · simp [view, lt, show α ≠ (c.reg a).toNat by omega]
  case print a =>
    refine congrArg (AdditionRAM.Config.mk _ · _) (funext ?_)
    rintro (_ | r) <;> simp [view, Instr.exec, summary_concat]
  case jumpIfZero a target =>
    exact congrArg (fun k => AdditionRAM.Config.mk (min k _) _ _) (if_congr (BitVec.toNat_inj (x := c.reg a) (y := 0)) rfl rfl)

/-- A stream gives guesses: in each step, the word at its head. -/
theorem run_eq_view {r : List ℕ} {t : ℕ} (guess : ∀ i < t, g i = (p.run w x r i).stream.headD 0 % 2 ^ w) :
    (machine p (2 ^ w) x g).run t = view p (p.run w x r t) := by
  induction t with
  | zero =>
    refine (AdditionRAM.Config.mk.injEq ..).mpr ⟨by simp [Program.run], funext ?_, by simp [machine, Program.run]⟩
    rintro (_ | r) <;> rfl
  | succ t ih =>
    rw [RegisterMachine.run, ih fun i _ => guess i (by omega)]
    exact step_view fun _ _ => by rw [guess t t.lt_succ_self, Nat.mod_mod]

/-- Guesses give a stream: those that are used, followed by anything. -/
theorem exists_stream (t : ℕ) (rest : List ℕ) :
    ∃ r, (machine p (2 ^ w) x g).run t = view p (p.run w x r t) ∧ (p.run w x r t).stream = rest := by
  induction t generalizing rest with
  | zero => exact ⟨rest, run_eq_view nofun, rfl⟩
  | succ t ih =>
    by_cases draws : ∃ d, p[((machine p (2 ^ w) x g).run t).pc]? = some (.draw d)
    · obtain ⟨r, eq, stream⟩ := ih (g t :: rest)
      rw [eq, getElem?_view] at draws
      obtain ⟨d, current⟩ := draws
      exact ⟨r, (congrArg _ eq).trans (step_view (by simp [stream])), by simp [Program.run, current, Instr.exec, stream]⟩
    · obtain ⟨r, eq, stream⟩ := ih rest
      rw [eq, getElem?_view] at draws
      refine ⟨r, (congrArg _ eq).trans (step_view fun d h => absurd ⟨d, h⟩ draws), ?_⟩
      rw [Program.run_succ, Program.next]
      generalize p[(p.run w x r t).pc]? = instr at draws
      rcases instr with _ | _ | _ <;> first | exact stream | exact absurd ⟨_, rfl⟩ draws

theorem stream_nil (t : ℕ) : (p.run w x [] t).stream = [] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Program.run_succ, Program.next]
    rcases p[(p.run w x [] t).pc]? with _ | _ | _ <;> simp [Instr.exec, Config.assign, ih]

/-- The last line means that the program has halted, and the next digit of the state is register 0. -/
def readAnswer (p : Program) (W s : ℕ) : ℕ := if s % (p.length + 1) = p.length then s / (p.length + 1) % (W + 2) - 1 else 0

theorem outputs_iff {r : List ℕ} {t : ℕ} (h : (machine p (2 ^ w) x g).run t = view p (p.run w x r t)) (v : ℕ) :
    p.Outputs w x r [v] t ↔ readAnswer p (2 ^ w) (((machine p (2 ^ w) x g).automaton (2 ^ w + 2)).state t) = v + 1 := by
  rw [← RegisterMachine.unpack_run (machine_below (Nat.two_pow_pos w))] at h
  rw [Program.Outputs, readAnswer]
  generalize Automaton.state _ t = s, p.run w x r t = c at h
  have pc : s % (p.length + 1) = min c.pc p.length := congrArg (·.pc) h
  have output : (s / (p.length + 1) / 1 % (2 ^ w + 2)) % (2 ^ w + 2) = summary c.output := congrArg (·.reg 0) h
  rw [Nat.div_one, Nat.mod_mod] at output
  rw [pc, output]
  rcases c.output with _ | ⟨_, _ | _⟩ <;> grind [summary]

end Simulation

open Simulation in
/-- **Every word RAM is an automaton whose steps take constant time.** -/
def simulation (p : Program) : Simulation p where
  automaton W x g := (machine p W x g).automaton (W + 2)
  answer := readAnswer p
  size := p.length + (operands p).registers
  below _ _ _ := RegisterMachine.automaton_below (Nat.le_add_left ..)
  deterministic _ _ _ := outputs_iff (run_eq_view fun i _ => by simp [stream_nil])
  complete w x r t v h := ⟨fun i => if i < t then (p.run w x r i).stream.headD 0 % 2 ^ w else 0,
    fun i => by dsimp only; split; exacts [Nat.mod_lt _ (Nat.two_pow_pos w), Nat.two_pow_pos w], fun _ le => ite_eq_right (not_lt.2 le),
    (outputs_iff (run_eq_view fun _ lt => ite_eq_left lt) v).1 h⟩
  sound _ _ _ t v h := (exists_stream t []).imp fun _ eq => (outputs_iff eq.1 v).2 h
  steps := machine_steps
  num_answer _ _ := by unfold readAnswer; const_time

theorem nonempty_simulation (p : Program) : Nonempty (Simulation p) := ⟨simulation p⟩

end RamLinearTime
