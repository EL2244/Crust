import Shared.Complexity.Definitions.Classes
import Shared.ProofSystems.CNF

/-!
# Definitions

Circuits, formulas, deterministic multitape machines and `DTIME` come from the shared library. This file adds
alternating machines, quantified Boolean formulas and the paper's random-access machines.
-/

noncomputable section

namespace SizeDepth

open Complexity ProofSystems

/-- A deterministic machine turns `n`, written in unary, into `g n`, written in binary, in time `O(T(n))`. -/
def ConstructibleIn (g T : ℕ → ℕ) : Prop :=
  ∃ (M : TuringMachine) (c : ℕ), M.ComputesIn (fun n : ℕ => Binary.mk (g n)) fun n => c * T n + c

/-! ## Alternating time -/

/-- The four kinds of states of an alternating machine. -/
inductive StateKind
  | existential | universal | accepting | rejecting

/-- One move: the next state, the movement of the input head, and what each head on a work tape writes and where it
goes. A cell holds a bit or is blank. -/
structure AlternatingMachine.Action (states tapes : ℕ) where
  next : Fin states
  inputMove : Move
  write : Fin tapes → Option Bool
  move : Fin tapes → Move

/-- An alternating multitape machine. Given its state and the cells under its heads, it has a choice of two moves. -/
structure AlternatingMachine where
  (states tapes : ℕ)
  start : Fin states
  kind : Fin states → StateKind
  action : Fin states → Option Bool → (Fin tapes → Option Bool) → (choice : Bool) → AlternatingMachine.Action states tapes

namespace AlternatingMachine

variable (Z : AlternatingMachine) (x : List Bool)

/-- A configuration. -/
structure Config where
  state : Fin Z.states
  inputHead : ℕ
  tape : Fin Z.tapes → ℤ → Option Bool
  head : Fin Z.tapes → ℤ

/-- At the start the work tapes are blank, and the input head is on the first bit. -/
def initial : Z.Config := { state := Z.start, inputHead := 1, tape := fun _ _ => none, head := fun _ => 0 }

/-- One step on the input `x`, exactly as for a deterministic machine once the choice is made. Every head moves by at
most one cell, so there is no random access to the input. -/
def step (c : Z.Config) (choice : Bool) : Z.Config :=
  let a := Z.action c.state (TuringMachine.inputCell x c.inputHead) (fun k => c.tape k (c.head k)) choice
  { state := a.next
    inputHead := min (c.inputHead + a.inputMove.offset).toNat (x.length + 1)
    tape := fun k i => if i = c.head k then a.write k else c.tape k i
    head := fun k => c.head k + (a.move k).offset }

/-- The machine accepts from the configuration `c`. -/
inductive Accepts : Z.Config → Prop
  | accepting {c} : Z.kind c.state = .accepting → Accepts c
  | existential {c} (choice : Bool) : Z.kind c.state = .existential → Accepts (Z.step x c choice) → Accepts c
  | universal {c} : Z.kind c.state = .universal → (∀ choice, Accepts (Z.step x c choice)) → Accepts c

/-- Every path from the configuration `c` halts within `t` steps. -/
inductive HaltsWithin : Z.Config → ℕ → Prop
  | halted {c t} : Z.kind c.state = .accepting ∨ Z.kind c.state = .rejecting → HaltsWithin c t
  | step {c t} : (∀ choice, HaltsWithin (Z.step x c choice) t) → HaltsWithin c (t + 1)

end AlternatingMachine

/-- The languages accepted by an alternating machine all of whose paths, on all inputs, have length `O(T(n))`. -/
def ATIME (T : ℕ → ℕ) : Set Lang :=
  {L | ∃ (Z : AlternatingMachine) (c : ℕ), ∀ x,
    Z.HaltsWithin x Z.initial (c * T x.length + c) ∧ (Z.Accepts x Z.initial ↔ x ∈ L)}

/-! ## Quantified Boolean formulas -/

/-- A list of quantifiers, outermost first, followed by a matrix in conjunctive normal form. The quantifier `(true, v)`
is `∀ v`, and `(false, v)` is `∃ v`. Variables are named in binary, as in the paper. The library's `TQBF` names them in
unary, which would change the exponent. -/
abbrev QuantifiedFormula : Type := List (Bool × Binary ℕ) × CNF (Binary ℕ)

namespace QuantifiedFormula

/-- No variable is quantified twice, and every variable of the matrix is quantified. -/
def IsClosed (Φ : QuantifiedFormula) : Prop :=
  (Φ.1.map Prod.snd).Nodup ∧ ∀ C ∈ Φ.2, ∀ l ∈ C, l.1 ∈ Φ.1.map Prod.snd

/-- The formula with this matrix and these quantifiers is true when its free variables have the values `a`. -/
def Holds (matrix : CNF (Binary ℕ)) : List (Bool × Binary ℕ) → (Binary ℕ → Bool) → Prop
  | [], a => matrix.Holds a
  | (true, v) :: rest, a => ∀ b, Holds matrix rest (Function.update a v b)
  | (false, v) :: rest, a => ∃ b, Holds matrix rest (Function.update a v b)

end QuantifiedFormula

/-- The bit strings that encode true closed quantified Boolean formulas. The code has the usual length, up to a constant factor:
one bit for each clause and for each binary digit of each occurrence of a variable (`codeLength_formula` in `Sanity.lean`). -/
def QBF : Lang := encode '' {Φ : QuantifiedFormula | Φ.IsClosed ∧ QuantifiedFormula.Holds Φ.2 Φ.1 fun _ => false}

/-! ## Random-access machines -/

/-- A word of `w` bits. -/
abbrev Word (w : ℕ) : Type := Binary (Fin (2 ^ w))

/-- A processor, for every word length `w`. Its whole state is one word. In a step it reads the cell `readAddress s`,
passes from the state `s` to `s' = next s (content of that cell)`, and writes `writeData s'` to the cell
`writeAddress s'`. Its first state may depend on the length of the input and on the number of input bits in a cell. -/
structure RAM where
  start : ∀ w, (length bitsPerCell : ℕ) → Word w
  readAddress : ∀ {w}, Word w → Word w
  next : ∀ {w}, Word w → Word w → Word w
  writeAddress : ∀ {w}, Word w → Word w
  writeData : ∀ {w}, Word w → Word w

/-- A deterministic machine computes `f` in space polynomial in the length of its input. -/
def InPolySpace {α : Type} [Coded α] {β : α → Type} [∀ a, Coded (β a)] (f : ∀ a, β a) : Prop :=
  ∃ (M : TuringMachine) (c : ℕ), ∀ a,
    (∃ t, M.Outputs (encode a) (encode (f a)) t) ∧ M.UsesSpace (encode a) ((codeLength a + 1) ^ c)

namespace RAM

variable (R : RAM)

/-- One Turing machine, given `w` in unary, computes the five maps in polynomial space. So a single instruction may do
anything that polynomial space can do with a word. -/
def IsUniform : Prop :=
  InPolySpace fun a : Σ w : ℕ, Word w × Word w × Binary ℕ × Binary ℕ =>
    let (s, d, length, bitsPerCell) := a.2
    (R.start a.1 length.val bitsPerCell.val, R.readAddress s, R.next s d, R.writeAddress s, R.writeData s)

/-- At the start, the cells `1, 2, …` hold the input in their `k` leading bits. All other bits are zero. -/
def initialMemory (w k : ℕ) (x : List Bool) (address : Word w) : Word w :=
  ⟨.ofNat _ <| match address.val.val with
    | 0 => 0
    | a + 1 => ∑ i ∈ Finset.range k, (x.getD (a * k + i) false).toNat * 2 ^ (w - 1 - i)⟩

/-- The state and the memory after `t` steps on the input `x`, with words of `w` bits and `k` input bits in a cell. -/
def run (w k : ℕ) (x : List Bool) : ℕ → Word w × (Word w → Word w)
  | 0 => (R.start w x.length k, initialMemory w k x)
  | t + 1 =>
    let (s, memory) := run w k x t
    let s' := R.next s (memory (R.readAddress s))
    (s', Function.update memory (R.writeAddress s') (R.writeData s'))

/-- With words of `w n` bits and `k n` input bits in a cell, an input of length `n` fits into the memory. -/
def InputFits (w k : ℕ → ℕ) : Prop := ∀ n, 1 ≤ k n ∧ k n ≤ w n ∧ n ≤ k n * (2 ^ w n - 1)

/-- After `O(T(n))` steps, and from then on, the last bit of the state tells whether the input is in `L`. -/
def Decides (w k : ℕ → ℕ) (L : Lang) (T : ℕ → ℕ) : Prop :=
  ∃ c, ∀ x, ∀ t ≥ c * T x.length + c, (R.run (w x.length) (k x.length) x t).1.val.val % 2 = 1 ↔ x ∈ L

end RAM

end SizeDepth
