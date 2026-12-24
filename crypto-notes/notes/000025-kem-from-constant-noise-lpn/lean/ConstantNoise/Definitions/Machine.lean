import ConstantNoise.Definitions.Strings

/-!
# The cost model

Attackers and solvers are programs for one and the same machine, which has random-access memory, random bits, jumps
and subroutines. The cost of a program is its number of lines plus its number of bit operations in the worst case.
-/

noncomputable section
namespace ConstantNoise
variable {Q Name α : Type}

/-! ## What a program does, seen from outside -/

/-- An algorithm that draws random bits and asks queries of the type `Q`. How it goes on may depend in any way on the
bits and on the answers. -/
inductive Strategy (Q : Type)
  | output (y : Tape)
  | draw (l : ℕ) (next : Str l → Strategy Q)
  | ask (q : Q) (next : Tape → Strategy Q)

/-- The law of the output, if `oracle earlier q` is the law of the answer to `q` after the queries `earlier`. -/
def Strategy.run (oracle : List Q → Q → Law Tape) : Strategy Q → (earlier : List Q) → Law Tape
  | output y, _ => .pure y
  | draw l next, earlier => (unif (Str l)).bind fun x => (next x).run oracle earlier
  | ask q next, earlier => (oracle earlier q).bind fun x => (next x).run oracle (q :: earlier)

open Classical in
/-- At most `m` queries of the given kind are asked, whatever the random bits and the answers are. -/
def Strategy.AsksAtMost (kind : Q → Prop) : Strategy Q → (m : ℕ) → Prop
  | output _, _ => True
  | draw _ next, m => ∀ x, (next x).AsksAtMost kind m
  | ask q next, m => if kind q then 0 < m ∧ ∀ x, (next x).AsksAtMost kind (m - 1) else ∀ x, (next x).AsksAtMost kind m

/-! ## Memory -/

/-- There are separate address spaces. In each of them any string is an address, and one address gives access to any
number of consecutive bits. -/
structure Position where
  space : ℕ
  address : List F2
  offset : ℕ

/-- A position that has not been written holds `none`, and reads as 0. -/
abbrev Memory : Type := Position → Option F2

def Memory.read (m : Memory) (p : Position) : Tape := fun i => (m ⟨p.space, p.address, p.offset + i⟩).getD 0

/-- Write the first `l` bits of `x`, from the position `p` on. -/
def Memory.write (m : Memory) (p : Position) (l : ℕ) (x : Tape) : Memory := fun q =>
  if q.space = p.space ∧ q.address = p.address ∧ p.offset ≤ q.offset ∧ q.offset < p.offset + l then
    some (x (q.offset - p.offset))
  else m q

/-- The input, the queries, their answers and the output are passed in four fixed arrays. -/
def inputArray : Position := ⟨0, [], 0⟩
def queryArray : Position := ⟨1, [], 0⟩
def answerArray : Position := ⟨2, [], 0⟩
def outputArray : Position := ⟨3, [], 0⟩

/-- An operand is named in the text of the program, or its address is the `length` bits at another operand. -/
inductive Operand
  | fixed (space offset : ℕ)
  | computed (space offset : ℕ) (pointer : Operand) (length : ℕ)

def Operand.position (m : Memory) : Operand → Position
  | fixed space offset => ⟨space, [], offset⟩
  | computed space offset pointer length => ⟨space, List.ofFn ((m.read (pointer.position m)).take length), offset⟩

/-- An address that is computed during the run costs its length. -/
def Operand.cost : Operand → ℕ
  | fixed .. => 0
  | computed _ _ pointer length => length + pointer.cost

/-! ## Instructions -/

/-- An oracle, as the machine sees it: the query that a content of the query array stands for, the number of bits in
an answer, and the cost of asking. -/
structure Oracle (Q : Type) where
  query : Tape → Q
  answerLength : ℕ
  cost : ℕ

inductive Instruction (Name : Type)
  /-- Apply `f` to each of `l` pairs of bits. This can copy or add strings, and for `l = 1` it is any gate. -/
  | compute (f : F2 → F2 → F2) (l : ℕ) (target a b : Operand)
  /-- Draw `l` random bits. -/
  | draw (l : ℕ) (target : Operand)
  /-- Ask the oracle of this name. -/
  | query (name : Name)
  /-- Make an address space blank again. -/
  | release (space : ℕ)
  | jump (line : ℕ)
  | jumpIf (bit : Operand) (line : ℕ)
  | call (line : ℕ)
  /-- Return from a subroutine, or halt. -/
  | ret

variable (oracles : Name → Oracle Q)

def Instruction.cost : Instruction Name → ℕ
  | compute _ l target a b => max 1 (l + target.cost + a.cost + b.cost)
  | draw l target => max 1 (l + target.cost)
  | query name => (oracles name).cost
  | jumpIf bit _ => 1 + bit.cost
  | _ => 1

/-- The memory after an instruction. Here `x` is what comes from outside: the random bits or the answer. -/
def Instruction.effect (m : Memory) (x : Tape) : Instruction Name → Memory
  | compute f l target a b => m.write (target.position m) l fun i => f (m.read (a.position m) i) (m.read (b.position m) i)
  | draw l target => m.write (target.position m) l x
  | query name => m.write answerArray (oracles name).answerLength x
  | release space => fun p => if p.space = space then none else m p
  | _ => m

/-- The machine has a stack of line numbers with the current line on top. An instruction replaces it by these. -/
def Instruction.nextLines (m : Memory) (current : ℕ) : Instruction Name → List ℕ
  | jump line => [line]
  | jumpIf bit line => [if m.read (bit.position m) 0 = 1 then line else current + 1]
  | call line => [line, current + 1]
  | ret => []
  | _ => [current + 1]

/-- An instruction seen from outside, if the run goes on as `next x`. -/
def Instruction.behaviour (m : Memory) (next : Tape → Strategy Q) : Instruction Name → Strategy Q
  | draw l _ => .draw l fun x => next (tape x)
  | query name => .ask ((oracles name).query (m.read queryArray)) next
  | _ => next 0

/-! ## Programs -/

/-- Fewer than `M` positions are written and not released. The entries of the stack are counted too. -/
def MemoryBelow (M : ℕ) (stack : List ℕ) (m : Memory) : Prop :=
  ∃ used : Finset Position, (∀ p ∉ used, m p = none) ∧ used.card + stack.length < M

/-- `Runs oracles program M stack m T A`: started with this stack and the memory `m`, the program behaves as `A`.
Whatever the random bits and the answers are, it halts within `T` bit operations and its memory stays below `M`. -/
inductive Runs (program : List (Instruction Name)) (M : ℕ) : List ℕ → Memory → ℕ → Strategy Q → Prop
  | halt {m T} : MemoryBelow M [] m → Runs program M [] m T (.output (m.read outputArray))
  | step {line stack m T i next} : MemoryBelow M (line :: stack) m → program[line]? = some i →
      (∀ x, Runs program M (i.nextLines m line ++ stack) (i.effect oracles m x) T (next x)) →
      Runs program M (line :: stack) m (i.cost oracles + T) (i.behaviour oracles m next)

/-- One program, of at most this cost and with memory below `M`, behaves as `A a` on every input `a`. -/
def HasProgram [Format α] (A : α → Strategy Q) (cost : ℝ) (M : ℕ) : Prop :=
  ∃ (program : List (Instruction Name)) (T : ℕ), (program.length + T : ℕ) ≤ cost ∧
    ∀ a, Runs oracles program M [0] (Memory.write (fun _ => none) inputArray (bitLength α) (tape a)) T (A a)

end ConstantNoise
