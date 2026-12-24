import Mathlib
/-!
# Problems, time and space, and the random-access machine (Section 6.1)
-/
namespace SatTimeSpace

/-- A promise problem relates its yes-instances to `true` and its no-instances to `false`. -/
abbrev Problem := List Bool → Bool → Prop

/-- A model of deterministic computation. -/
structure Model where
  Program : Type
  /-- `Answers P x b T s`: on the input `x`, the program `P` halts with the answer `b`, in time at
  most `T` and space at most `s`. -/
  Answers : Program → List Bool → Bool → ℕ → ℕ → Prop

/-- Some program answers every sufficiently long instance correctly, in time `T n` and space `s n`,
where `n` is the number of its bits. Nothing is required on other strings. -/
def Model.Solves (M : Model) (A : Problem) (T s : ℕ → ℝ) : Prop :=
  ∃ (P : M.Program) (n₀ : ℕ), ∀ x b, A x b → n₀ ≤ x.length →
    ∃ time space : ℕ, time ≤ T x.length ∧ space ≤ s x.length ∧ M.Answers P x b time space

/-- The problem is solved in time n^c and space n^ε. -/
def Model.SolvesIn (M : Model) (A : Problem) (c ε : ℝ) : Prop :=
  M.Solves A (fun n => (n : ℝ) ^ c) (fun n => (n : ℝ) ^ ε)

namespace RAM

/-- An operand names a register directly, or indirectly through the content of a register. -/
inductive Operand where
  | direct (r : ℕ)
  | indirect (r : ℕ)

inductive Operation where
  | add | sub | mul | div | shl | shr | and | or | xor

/-- Subtraction stops at 0. Division rounds down, and gives 0 for the divisor 0. -/
def Operation.eval : Operation → ℕ → ℕ → ℕ
  | .add, u, v => u + v
  | .sub, u, v => u - v
  | .mul, u, v => u * v
  | .div, u, v => u / v
  | .shl, u, v => u <<< v
  | .shr, u, v => u >>> v
  | .and, u, v => u &&& v
  | .or, u, v => u ||| v
  | .xor, u, v => u ^^^ v

inductive Instruction where
  /-- Store a constant. -/
  | const (dst : Operand) (c : ℕ)
  /-- Store the result of an operation on two registers. -/
  | bin (op : Operation) (dst a b : Operand)
  /-- Store the input bit at the position held in a register, or 2 beyond the end of the input. -/
  | read (dst a : Operand)
  /-- Store the length of the input. -/
  | length (dst : Operand)
  /-- Jump if a register holds 0. -/
  | jumpIfZero (a : Operand) (target : ℕ)
  /-- Halt with an answer. -/
  | halt (answer : Bool)

/-- The number of the current instruction and the contents of the registers. -/
structure Config where
  pc : ℕ
  reg : ℕ → ℕ

/-- At the start, register 0 holds the argument `a`, and all others hold 0. The argument is 0
except in local reductions. -/
def Config.initial (a : ℕ) : Config := ⟨0, Pi.single 0 a⟩

/-- The number of the register that an operand names. -/
def Config.addr (C : Config) : Operand → ℕ
  | .direct r => r
  | .indirect r => C.reg r

def Config.get (C : Config) (a : Operand) : ℕ := C.reg (C.addr a)

/-- Write one register and go to the next instruction. -/
def Config.put (C : Config) (dst : Operand) (v : ℕ) : Config :=
  ⟨C.pc + 1, Function.update C.reg (C.addr dst) v⟩

/-- The effect of an instruction, when the read-only input is `x`. -/
def Instruction.exec (x : List Bool) (C : Config) : Instruction → Config
  | .const dst c => C.put dst c
  | .bin op dst a b => C.put dst (op.eval (C.get a) (C.get b))
  | .read dst a => C.put dst (x[C.get a]?.elim 2 Bool.toNat)
  | .length dst => C.put dst x.length
  | .jumpIfZero a target => ⟨if C.get a = 0 then target else C.pc + 1, C.reg⟩
  | .halt _ => C

/-- The configuration of the program `P` after `t` steps, on the input `x` and the argument `a`. -/
def run (P : List Instruction) (x : List Bool) (a : ℕ) : ℕ → Config
  | 0 => .initial a
  | t + 1 =>
    let C := run P x a t
    match P[C.pc]? with
    | some i => i.exec x C
    | none => C

/-- At most `s` registers are nonzero, wherever they lie, and each holds at most `s` bits. -/
def Config.InSpace (C : Config) (s : ℕ) : Prop :=
  (Function.support C.reg).encard ≤ s ∧ ∀ r, C.reg r < 2 ^ s

end RAM

open RAM in
/-- The deterministic random-access machine. Every instruction takes one step. -/
def RAM : Model where
  Program := List Instruction
  Answers P x b T s := P[(run P x 0 T).pc]? = some (.halt b) ∧ ∀ t ≤ T, (run P x 0 t).InSpace s

end SatTimeSpace
