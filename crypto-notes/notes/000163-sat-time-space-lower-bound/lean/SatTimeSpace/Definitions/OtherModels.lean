import SatTimeSpace.Definitions.RAM
import Shared.Complexity.Definitions.WordRAM
import Shared.LinearAlgebra.Definitions.Growth
/-!
# Other models (Appendix B.2)
-/
noncomputable section
namespace SatTimeSpace

/-! ## Random-access Turing machines

This is a multitape Turing machine with a read-only input, whose heads can also jump. Definitions in
the literature differ in which tapes may hold an address, and in whether a jump erases it. Here any
work tape may, and the machine chooses whether to erase. The cells of every tape are numbered from 0,
and a head that moves left from cell 0 stays there. -/

namespace TM

/-- A head moves by at most one cell, or jumps to the cell whose number is on the tape `index`. -/
inductive Motion (tapes : ℕ) where
  | left | stay | right
  | jump (index : Fin tapes)

/-- What happens in one step. -/
structure Action (states symbols tapes : ℕ) where
  /-- The next state, or the answer with which the machine halts. -/
  next : Fin states ⊕ Bool
  /-- For each work tape, the symbol to write under its head, or `none` to erase the whole tape. -/
  write : Fin tapes → Option (Fin (symbols + 2))
  inputMotion : Motion tapes
  motion : Fin tapes → Motion tapes

/-- The alphabet consists of the blank 0, the symbol 1 and `symbols` others. The action depends on
the state, the input bit under the input head (`none` at the end), and the symbols under the other
heads. -/
structure Machine where
  (states symbols tapes : ℕ)
  start : Fin states
  action : Fin states → Option Bool → (Fin tapes → Fin (symbols + 2)) → Action states symbols tapes

structure Config (M : Machine) where
  state : Fin M.states ⊕ Bool
  inputHead : ℕ
  tape : Fin M.tapes → ℕ →₀ Fin (M.symbols + 2)
  head : Fin M.tapes → ℕ

/-- Where a head goes from the cell `p`. An address is in binary, with its lowest digit in cell 0.
Every symbol other than 1 counts as the digit 0. -/
def Config.target {M : Machine} (C : Config M) (p : ℕ) : Motion M.tapes → ℕ
  | .left => p - 1
  | .stay => p
  | .right => p + 1
  | .jump k => ∑ i ∈ (C.tape k).support, if (C.tape k i : ℕ) = 1 then 2 ^ i else 0

/-- One step. A jump goes to the address that the tape held before this step wrote on it or erased it.
The input head goes no further than the end of the input. -/
def step (M : Machine) (x : List Bool) (C : Config M) : Config M :=
  match C.state with
  | .inr _ => C
  | .inl q =>
    let a := M.action q x[C.inputHead]? fun k => C.tape k (C.head k)
    { state := a.next
      inputHead := min (C.target C.inputHead a.inputMotion) x.length
      tape := fun k => (a.write k).elim 0 ((C.tape k).update (C.head k))
      head := fun k => C.target (C.head k) (a.motion k) }

/-- The configuration after `t` steps. At the start all work tapes are blank. -/
def run (M : Machine) (x : List Bool) : ℕ → Config M
  | 0 => ⟨.inl M.start, 0, fun _ => 0, fun _ => 0⟩
  | t + 1 => step M x (run M x t)

/-- Each work tape has at most `s` cells that are not blank, wherever they lie, and the position of
its head has at most `s` bits. -/
def Config.InSpace {M : Machine} (C : Config M) (s : ℕ) : Prop :=
  ∀ k, (C.tape k).support.card ≤ s ∧ C.head k < 2 ^ s

end TM

def randomAccessTM : Model where
  Program := TM.Machine
  Answers M x b T s := (TM.run M x T).state = .inr b ∧ ∀ t ≤ T, (TM.run M x t).InSpace s

/-! ## The word RAM -/

/-- An input as words: its length, and then its bits, `w` to a word. -/
def packed (w : ℕ) (x : List Bool) : List ℕ :=
  x.length :: (List.range (x.length ⌈/⌉ w)).map fun j =>
    ∑ i ∈ Finset.range w, (x.getD (j * w + i) false).toNat * 2 ^ i

/-- The word RAM of the shared library. A program comes with a constant κ, has words of about
κ log n bits, and reads a whole word of the input in one step. In space `s` it keeps to the first `s`
words of its memory. -/
def wordRAM : Model where
  Program := Complexity.WordRAM.Program × ℕ
  Answers := fun (P, κ) x b T s =>
    let w := κ * (x.length.log2 + 1)
    P.Outputs w (packed w x) [] [b.toNat] T ∧ P.UsesSpace w (packed w x) [] s

/-! ## The RAM with logarithmic cost

The programs are those of the RAM, but they pay for the lengths of the numbers that they handle.
`Nat.size` is the number of bits. -/

namespace RAM

def Instruction.operands : Instruction → List Operand
  | .const dst _ | .length dst => [dst]
  | .bin _ dst a b => [dst, a, b]
  | .read dst a => [dst, a]
  | .jumpIfZero a _ => [a]
  | .halt _ => []

/-- Step `t` costs 1, and for each operand the bits of its address and of its old and new content. -/
def logCost (P : List Instruction) (x : List Bool) (t : ℕ) : ℕ :=
  let old := run P x 0 t
  let new := run P x 0 (t + 1)
  let addresses := (P[old.pc]?.elim [] Instruction.operands).map old.addr
  1 + (addresses.map fun r => r.size + (old.reg r).size + (new.reg r).size).sum

end RAM

open RAM in
/-- The time is the cost of all steps together, and the space is the number of bits in all registers
together. Only finitely many registers are ever nonzero. -/
def logCostRAM : Model where
  Program := List Instruction
  Answers P x b T s := ∃ steps, P[(run P x 0 steps).pc]? = some (.halt b) ∧
    ∑ t ∈ Finset.range steps, logCost P x t ≤ T ∧ ∀ t ≤ steps, ∑ᶠ r, ((run P x 0 t).reg r).size ≤ s

/-! ## Any model that a RAM simulates -/

/-- Time T and space s in the model become time T s^k polylog n and space s^k polylog n on a RAM. -/
def Model.SimulatedByRAM (M : Model) : Prop :=
  ∃ k : ℕ, ∀ P, ∃ Q polylog, Shared.PolylogBounded polylog ∧ ∀ x b T s, M.Answers P x b T s →
    let overhead := (s + 1) ^ k * polylog x.length
    RAM.Answers Q x b ((T + 1) * overhead) overhead

end SatTimeSpace
