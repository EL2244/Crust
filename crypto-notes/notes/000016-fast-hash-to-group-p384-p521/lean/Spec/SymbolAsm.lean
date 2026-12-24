import Spec.Symbol
import Isa.Run

/-!
# The steps in assembly

The instructions of `step` and `steps2` in `code/c/symbol.c`, in the processor model of note 000015. The compiler
chooses the registers, so they are a parameter: `ρ` gives the number of the register of each operand.
-/
namespace Symbol.Asm
open Isa Isa.Core Isa.X86

/-- The operands of the `asm` statements. -/
inductive Name where
  | a | g | c | s | t | z | p | i | o | zero | n | h | one | ones
  deriving DecidableEq

def x86 (ρ : Name → Nat) : List Instr :=
  let r (k : Name) : Operand := .r (ρ k) 64
  let ins (m : SMn) (ops : List Operand) : Instr := { mn := .s m, ops }
  [ins .mov [r .z, r .c],
   ins .lea [r .i, .mem { base := some (ρ .c), disp := 1 }],
   ins .xor [r .t, r .a],
   ins .sar [r .z, .imm 63],
   ins .mov [r .p, r .a],
   ins .xor [r .p, r .z],
   ins .neg [r .c],
   ins .sar [r .g, .imm 1],
   ins .mov [r .o, r .a],
   ins (.cmov .ae) [r .p, r .zero],
   ins .sbb [r .z, .imm 0],
   ins (.cmov .ae) [r .c, r .i],
   ins (.cmov .b) [r .a, r .g],
   ins .sub [r .g, r .p],
   ins .or [r .o, r .a],
   ins .xor [r .s, r .o]]

def a64 (ρ : Name → Nat) : List Instr :=
  let r (k : Name) : A64.Src := .reg (ρ k) .lsl 0
  List.map (fun i => { mn := .a i })
  [.logic .and true false true A64.zr (ρ .g) (.imm 1),                     -- tst
   .logic .eor false false true (ρ .p) (ρ .a) (.reg (ρ .c) .asr 63),
   .csel .csel true (ρ .p) (ρ .p) A64.zr .ne,
   .bitfield .sbfm true (ρ .h) (ρ .g) 1 63,                                -- asr
   .addsub false false true (ρ .i) (ρ .c) (.imm 1),
   .ccmp false true (ρ .c) (.imm 0) 8 .ne,
   .csel .csel true (ρ .n) (ρ .h) (ρ .a) .ge,
   .logic .eor false false true (ρ .t) (ρ .t) (r .a),
   .addsub true false true (ρ .g) (ρ .h) (r .p),
   .csel .csneg true (ρ .c) (ρ .i) (ρ .c) .lt,
   .logic .orr false false true (ρ .i) (ρ .a) (r .n),
   .logic .eor false false true (ρ .s) (ρ .s) (r .i)]

/-- Two steps, in the halves of vector registers; the new `a` comes in `n`. -/
def lanes (ρ : Name → Nat) : List Instr :=
  let r (k : Name) : Operand := .v (ρ k) 128
  let ins (m : VMn) (ops : List Operand) : Instr := { mn := .v m, ops }
  [ins .vpandq [r .o, r .g, r .one],
   ins .vpsraq [r .z, r .c, .imm 63],
   ins .vpsubq [r .o, r .zero, r .o],
   ins .vpsraq [r .g, r .g, .imm 1],
   ins .vpandn [r .n, r .z, r .o],
   ins .vpternlogq [r .o, r .z, r .a, .imm 0x60],
   ins .vpxorq [r .c, r .c, r .n],
   ins .vpternlogq [r .n, r .g, r .a, .imm 0xca],
   ins .vpsubq [r .g, r .g, r .o],
   ins .vpsubq [r .c, r .c, r .ones],
   ins .vpxorq [r .t, r .t, r .a],
   ins .vpternlogq [r .s, r .n, r .a, .imm 0x1e]]

def x86Names : List Name := [.a, .g, .c, .s, .t, .z, .p, .i, .o, .zero]
def laneNames : List Name := [.a, .g, .c, .s, .t, .z, .o, .n, .zero, .one, .ones]
def a64Names : List Name := [.a, .g, .c, .s, .t, .n, .h, .p, .i]

/-- The operands have different registers, all below `k`. -/
def Apart (ρ : Name → Nat) (names : List Name) (k : Nat) : Prop :=
  (names.map ρ).Nodup ∧ ∀ x ∈ names, ρ x < k

instance (ρ : Name → Nat) (names : List Name) (k : Nat) : Decidable (Apart ρ names k) := by
  unfold Apart; infer_instance

/-- The instructions lie one after the other from address `a` up to address `b`. -/
def At (env : Env) : List Instr → W → W → Prop
  | [], a, b => a = b
  | i :: l, a, b => ∃ next, env.code a = some (i, next) ∧ At env l next b

/-- The addresses of `n` instructions that follow one another from `a` on. -/
def places (env : Env) : Nat → W → List W
  | 0, _ => []
  | n + 1, a => a :: ((env.code a).map fun i => places env n i.2).getD []

/-- Run from `s`, the code ends at `b` in a state with `Q` and the same memory. It makes no access,
and the observer of the model sees nothing but the addresses of the instructions, in their order. -/
def Runs (env : Env) (code : List Instr) (s : State) (b : W) (Q : (Loc → W) → Prop) : Prop :=
  ∀ u, ∃ s' events, run env code.length u s = some (s', events) ∧ s'.rip = b ∧ s'.mem = s.mem ∧ Q s'.reg ∧
    events = (places env code.length s.rip).map (⟨·, 0, 0, false, []⟩)

/-- The five words, with `a` taken from the operand `x`. -/
def regs (loc : Name → Loc) (x : Name) (reg : Loc → W) : Regs :=
  ⟨reg (loc x), reg (loc .g), reg (loc .c), reg (loc .s), reg (loc .t)⟩

/-- The flags, which the two scalar statements declare as changed. -/
def flags : List Loc := [.cf, .zf, .sf, .of]

end Symbol.Asm
