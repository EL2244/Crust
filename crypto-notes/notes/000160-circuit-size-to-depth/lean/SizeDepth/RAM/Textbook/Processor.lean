import Shared.Complexity.WordRAM.Basic

/-!
# A program as a processor

The paper's RAM has one memory, and in every step it reads one cell and writes one cell. This file brings a program of the
textbook word RAM into that form, step for step. Cell 0 takes the writes that mean nothing, the next cells hold the input,
and the program's memory comes after them. States and cells are still made of unbounded numbers here.
-/

namespace SizeDepth.Textbook

open Complexity WordRAM

/-- The state of the processor: the last number printed, the write that is about to be made, the length of the input,
the number of the next instruction, and the registers. -/
structure State where
  (answer address data length pc : ℕ)
  reg : ℕ → ℕ

def State.start (length : ℕ) : State := { answer := 0, address := 0, data := 0, length, pc := 0, reg := fun _ => 0 }

/-- Go to the instruction `pc`, with nothing to write. -/
def State.goto (s : State) (pc : ℕ) : State := { s with pc, address := 0, data := 0 }

/-- Put the lowest `w` bits of `v` into the register `r`, and go to the next instruction. -/
def State.assign (s : State) (w r v : ℕ) : State :=
  { s.goto (s.pc + 1) with reg := fun j => if j = r then v % 2 ^ w else s.reg j }

/-- The cell that an instruction needs. -/
def State.readAddress (s : State) : Option Instr → ℕ
  | some (.load _ a) => s.length + 1 + s.reg a
  | some (.input _ a) => s.reg a + 1
  | _ => 0

/-- The effect of an instruction on words of `w` bits, when that cell holds `d`. A program that has halted has no
instruction. -/
def State.exec (s : State) (w d : ℕ) : Option Instr → State
  | none => s.goto s.pc
  | some (.const r v) => s.assign w r v
  | some (.op o r a b) => s.assign w r (o.eval (.ofNat w (s.reg a)) (.ofNat w (s.reg b))).toNat
  | some (.load r _) => s.assign w r d
  | some (.store a b) => { s.goto (s.pc + 1) with address := s.length + 1 + s.reg a, data := s.reg b }
  | some (.input r a) => s.assign w r (if s.reg a < s.length then min d 1 else 0)
  | some (.length r) => s.assign w r s.length
  | some (.draw r) => s.assign w r 0
  | some (.print a) => { s.goto (s.pc + 1) with answer := s.reg a }
  | some (.jumpIfZero a target) => s.goto (if s.reg a = 0 then target else s.pc + 1)

/-- The state and the memory after `t` steps. -/
def run (p : Program) (w length : ℕ) (memory : ℕ → ℕ) : ℕ → State × (ℕ → ℕ)
  | 0 => (.start length, memory)
  | t + 1 =>
    let (s, m) := run p w length memory t
    let s' := s.exec w (m (s.readAddress p[s.pc]?)) p[s.pc]?
    (s', Function.update m s'.address s'.data)

variable {p : Program} {w n k : ℕ} {x : List Bool} {c : Config w} {s : State} {m : ℕ → ℕ}

/-! ## It does what the program does -/

/-- The state `s` and the memory `m` stand for the configuration `c` on the input `x`. -/
structure Matches (x : List Bool) (c : Config w) (s : State) (m : ℕ → ℕ) : Prop where
  answer : s.answer = c.output.getLastD 0
  length : s.length = x.length
  pc : s.pc = c.pc
  reg : ∀ r, s.reg r = (c.reg r).toNat
  stream : c.stream = []
  input : ∀ i (h : i < x.length), min (m (i + 1)) 1 = x[i].toNat
  mem : ∀ a, m (x.length + 1 + a.toNat) = (c.mem a).toNat

theorem Matches.goto (h : Matches x c s m) {pc pc' : ℕ} (eq : pc' = pc) :
    Matches x { c with pc } (s.goto pc') (Function.update m 0 0) :=
  ⟨h.answer, h.length, eq, h.reg, h.stream, by simpa using h.input, by simpa using h.mem⟩

theorem Matches.assign (h : Matches x c s m) (r : ℕ) {u : BitVec w} {v : ℕ} (eq : .ofNat w v = u) :
    Matches x (c.assign r u) (s.assign w r v) (Function.update m 0 0) :=
  { h.goto (congrArg (· + 1) h.pc) with
    reg := fun j => by simp [State.assign, Config.assign, apply_ite BitVec.toNat, ← eq, h.reg] }

theorem Matches.exec (h : Matches x c s m) (i : Option Instr) :
    let s' := s.exec w (m (s.readAddress i)) i
    Matches x (i.elim c (·.exec (x.map Bool.toNat) c)) s' (Function.update m s'.address s'.data) := by
  obtain _ | i := i
  · exact h.goto h.pc
  cases i with
  | const r v => exact h.assign r rfl
  | op o r a b => exact h.assign r (by simp [h.reg])
  | load r a => exact h.assign r (by simp [State.readAddress, h.length, h.reg, h.mem])
  | length r => exact h.assign r (by simp [h.length])
  | input r a =>
    refine h.assign r (congrArg _ ?_)
    rw [State.readAddress, h.length, h.reg]
    split <;> simp [h.input, *]
  | draw r => exact { h.assign r (u := .ofNat w (c.stream.headD 0)) (v := 0) (by simp [h.stream]) with
      stream := congrArg List.tail h.stream }
  | print a => exact { h.goto (congrArg (· + 1) h.pc) with answer := by simp [State.exec, Instr.exec, h.reg] }
  | jumpIfZero a target => exact h.goto (by simp [h.reg, h.pc, BitVec.toNat_eq])
  | store a b =>
    refine ⟨h.answer, h.length, congrArg (· + 1) h.pc, h.reg, h.stream, fun i hi => ?_, fun a' => ?_⟩
    · rw [Function.update_of_ne (by simp only [State.exec, h.length]; omega), h.input]
    · simp [State.exec, Instr.exec, Function.update_apply, h.length, h.reg, h.mem, apply_ite BitVec.toNat, BitVec.toNat_inj]

/-- If the cells from 1 on are nonzero just where the input has ones, the processor arrives at the program's answer. -/
theorem answer_run (input : ∀ i, min (m (i + 1)) 1 = (x.getD i false).toNat) {y time : ℕ}
    (out : p.Outputs w (x.map Bool.toNat) [] [y] time) : (run p w x.length m time).1.answer = y := by
  have (t : ℕ) : Matches x (p.run w (x.map Bool.toNat) [] t) (run p w x.length m t).1 (run p w x.length m t).2 := by
    induction t with
    | zero =>
      refine ⟨rfl, rfl, rfl, fun _ => by simp [run, State.start, Program.run], rfl, fun i h => by simp [run, input, h],
        fun a => ?_⟩
      simpa [run, Program.run, Nat.add_right_comm] using input (x.length + a.toNat)
    | succ t ih =>
      have next (c : Config w) : p.next (x.map Bool.toNat) c = p[c.pc]?.elim c (·.exec (x.map Bool.toNat) c) := by
        unfold Program.next
        cases p[c.pc]? <;> rfl
      rw [Program.run_succ, next, ← ih.pc]
      exact ih.exec _
  rw [(this time).answer, out.2]
  rfl

/-! ## Its numbers stay small -/

/-- The register that an instruction writes, or the target of its jump. -/
def target : Instr → ℕ
  | .const r _ | .op _ r _ _ | .load r _ | .input r _ | .length r | .draw r | .jumpIfZero _ r => r
  | .store _ _ | .print _ => 0

/-- The program has at most `k` instructions, and it writes to registers and jumps to targets below `k`. -/
def Within (p : Program) (k : ℕ) : Prop := p.length ≤ k ∧ ∀ i ∈ p, target i < k

theorem exists_within (p : Program) : ∃ k, Within p k := by
  induction p with
  | nil => exact ⟨0, le_rfl, nofun⟩
  | cons i p ih =>
    obtain ⟨k, le, lt⟩ := ih
    exact ⟨k + target i + 1, by simp only [List.length_cons]; omega,
      List.forall_mem_cons.2 ⟨by omega, fun j hj => by have := lt j hj; omega⟩⟩

/-- The bounds on the state of such a program, with words of `w` bits and an input of length `n`. -/
structure State.Small (s : State) (w n k : ℕ) : Prop where
  answer : s.answer < 2 ^ w
  address : s.address ≤ n + 2 ^ w
  data : s.data < 2 ^ w
  length : s.length = n
  pc : s.pc ≤ k
  reg : ∀ r, s.reg r < 2 ^ w
  unused : ∀ r ≥ k, s.reg r = 0

namespace State.Small

theorem goto (h : s.Small w n k) {pc : ℕ} (le : pc ≤ k) : (s.goto pc).Small w n k :=
  { h with address := Nat.zero_le _, data := Nat.two_pow_pos w, pc := le }

theorem assign (h : s.Small w n k) (running : s.pc < k) {r v : ℕ} (lt : r < k) : (s.assign w r v).Small w n k :=
  { h.goto running with
    reg := fun j => by dsimp only [State.assign]; split; exacts [Nat.mod_lt _ (Nat.two_pow_pos w), h.reg j]
    unused := fun j le => (ite_eq_right (by omega)).trans (h.unused j le) }

theorem readAddress_le (h : s.Small w n k) (i : Option Instr) : s.readAddress i ≤ n + 2 ^ w := by
  have := h.length
  unfold State.readAddress
  split
  next a => have := h.reg a; omega
  next a => have := h.reg a; omega
  next => exact Nat.zero_le _

theorem exec (h : s.Small w n k) (hp : Within p k) (d : ℕ) : (s.exec w d p[s.pc]?).Small w n k := by
  cases eq : p[s.pc]? with
  | none => exact h.goto h.pc
  | some i =>
    have running : s.pc < k := (List.getElem?_eq_some_iff.1 eq).1.trans_le hp.1
    have lt := hp.2 i (List.mem_of_getElem? eq)
    cases i with
    | store a b => exact { h.goto running with address := h.readAddress_le (some (.load 0 a)), data := h.reg b }
    | print a => exact { h.goto running with answer := h.reg a }
    | jumpIfZero a target => exact h.goto (by split; exacts [lt.le, running])
    | _ => exact h.assign running lt

end State.Small

theorem small_run (hp : Within p k) (t : ℕ) : (run p w n m t).1.Small w n k := by
  induction t with
  | zero =>
    have pos := Nat.two_pow_pos w
    exact ⟨pos, Nat.zero_le _, pos, rfl, Nat.zero_le _, fun _ => pos, fun _ _ => rfl⟩
  | succ t ih => exact ih.exec hp _

end SizeDepth.Textbook
