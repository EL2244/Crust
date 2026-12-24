import UnconditionalEncryption.Attack.RAM.Sizes

/-!
# Where things are in Eve's input

Formulas for the dimensions of the scheme, and for the addresses of the parts of `Design.input`.
-/

noncomputable section
namespace UnconditionalEncryption.RAM
open Complexity Formula
open Function (update)
set_option synthInstance.maxSize 2048

/-- The variables of the attack. -/
inductive Var : Type
  /-- The entry of an array that is being computed: a cell, an execution, a gate or a bit of the message. -/
  | current
  | layout | earlierLayout | data | lookup | address
  | bobPuzzle | alicePuzzle | otherPuzzle | row | outerBlock | innerBlock | outerBit | innerBit
  deriving DecidableEq, Inhabited

/-! ## Dimensions -/

namespace Dim

def ℓ : Formula Var := input 0
def k : Formula Var := input 1
def lengths : Formula Var := input 2
def H : Formula Var := input 3
def L : Formula Var := input 4

/-- The dimensions of layout number `j`. -/
def w (j : Formula Var) : Formula Var := input (5 + j * 6)
def v (j : Formula Var) : Formula Var := input (5 + j * 6 + 1)
def addresses (j : Formula Var) : Formula Var := input (5 + j * 6 + 2)
def perCell (j : Formula Var) : Formula Var := input (5 + j * 6 + 3)
def groups (j : Formula Var) : Formula Var := input (5 + j * 6 + 4)
def groupSize (j : Formula Var) : Formula Var := input (5 + j * 6 + 5)

/-- The dimensions of the puzzle system at the address `S`. -/
def puzzles (S : Formula Var) : Formula Var := input S
def blocks (S : Formula Var) : Formula Var := input (S + 1)
def places (S : Formula Var) : Formula Var := blocks S * H
def systemLength (S : Formula Var) : Formula Var := 2 + puzzles S * blocks S * (L + 2)

end Dim

/-! ## Addresses -/

def outerAt : Formula Var := 5 + Dim.lengths * 6
def innerAt : Formula Var := outerAt + Dim.systemLength outerAt
def circuitAt : Formula Var := innerAt + Dim.systemLength innerAt

def Dim.gates : Formula Var := input circuitAt
def Dim.N : Formula Var := Dim.places outerAt * Dim.places innerAt
def Dim.databases (j : Formula Var) : Formula Var := Dim.groups j * (Dim.addresses j * Dim.w j)
def Dim.dataLength (j : Formula Var) : Formula Var := Dim.databases j + Dim.k * Dim.N * Dim.perCell j * (Dim.v j + Dim.w j)

def keyAt : Formula Var := circuitAt + (1 + Dim.gates * 8 + Dim.ℓ * 2)

/-- The databases and look-ups of layout number `j`. -/
def dataAt (j : Formula Var) : Formula Var := keyAt + total .earlierLayout j (Dim.dataLength (var .earlierLayout))

def offsetsAt : Formula Var := dataAt Dim.lengths
def aliceAt : Formula Var := offsetsAt + Dim.k * Dim.N
def bobAt : Formula Var := aliceAt + Dim.k * (Dim.places outerAt * Dim.L + 1)
def paddedAt : Formula Var := bobAt + Dim.k * (Dim.L + 1)

/-! ## The formulas are right -/

variable {ℓ : ℕ} {M : Memory} {ρ : Var → ℕ}

theorem Formula.Points.system {H L : ℕ} {S : PuzzleSystem H L} {p : Formula Var} (h : p.Points M ρ S) :
    (Dim.puzzles p).eval M ρ = 2 ^ S.m ∧ (Dim.blocks p).eval M ρ = S.blocks := ⟨h.stands.1, h.stands.2.1⟩

/-- The input of the machine is `D.input pad pk c`. -/
structure Given (M : Memory) (D : Design ℓ) (pad : Netlist (Fin D.k) (Fin ℓ)) (pk : D.PublicKey) (c : D.Ciphertext) : Prop where
  stands : Stands M.input 0 (D.input pad pk c)

namespace Given
variable {D : Design ℓ} {pad : Netlist (Fin D.k) (Fin ℓ)} {pk : D.PublicKey} {c : D.Ciphertext} (h : Given M D pad pk c)
include h

theorem header : Dim.ℓ.eval M ρ = ℓ ∧ Dim.k.eval M ρ = D.k ∧ Dim.lengths.eval M ρ = D.lengths ∧
    Dim.H.eval M ρ = D.protocol.H ∧ Dim.L.eval M ρ = D.protocol.L :=
  ⟨h.stands.1, h.stands.2.1, h.stands.2.2.1, h.stands.2.2.2.1, h.stands.2.2.2.2.1⟩

theorem H : Dim.H.eval M ρ = D.protocol.H := h.header.2.2.2.1
theorem L : Dim.L.eval M ρ = D.protocol.L := h.header.2.2.2.2

private theorem fromLayouts : (5 : Formula Var).Points M ρ (D.layout, D.protocol.outer, D.protocol.inner, pad, pk, c) :=
  ⟨h.stands.2.2.2.2.2⟩

theorem layout {a : Formula Var} {j : Fin D.lengths} (index : a.Is M ρ j) :
    (Dim.w a).eval M ρ = (D.layout j).w ∧ (Dim.v a).eval M ρ = (D.layout j).v ∧
    (Dim.addresses a).eval M ρ = 2 ^ (D.layout j).v ∧ (Dim.perCell a).eval M ρ = (D.layout j).perCell ∧
    (Dim.groups a).eval M ρ = (D.layout j).groups ∧ (Dim.groupSize a).eval M ρ = (D.layout j).groupSize := by
  obtain ⟨w, v, addresses, perCell, groups, groupSize, -⟩ := (h.fromLayouts.fst.apply (n := 6) index fun _ => rfl).stands
  exact ⟨w, v, addresses, perCell, groups, groupSize⟩

private theorem systemLength {S : PuzzleSystem D.protocol.H D.protocol.L} {p : Formula Var} (system : p.Points M ρ S) :
    (Dim.systemLength p).eval M ρ = (words S).length := by
  simp [Dim.systemLength, system.system, h.header, length_words_system]

private theorem fromOuter : outerAt.Points M ρ (D.protocol.outer, D.protocol.inner, pad, pk, c) :=
  h.fromLayouts.snd (by simp [h.header])

theorem outer : outerAt.Points M ρ D.protocol.outer := h.fromOuter.fst

private theorem fromInner : innerAt.Points M ρ (D.protocol.inner, pad, pk, c) := h.fromOuter.snd (h.systemLength h.outer)

theorem inner : innerAt.Points M ρ D.protocol.inner := h.fromInner.fst

private theorem fromCircuit : circuitAt.Points M ρ (pad, pk, c) := h.fromInner.snd (h.systemLength h.inner)

theorem circuit : circuitAt.Points M ρ pad := h.fromCircuit.fst

theorem gates : Dim.gates.eval M ρ = pad.1 := h.circuit.stands.1

theorem rows : (Dim.places outerAt).eval M ρ = D.protocol.outer.blocks * D.protocol.H := by
  simp only [Dim.places, eval_mul, h.outer.system, h.header]

theorem columns : (Dim.places innerAt).eval M ρ = D.protocol.inner.blocks * D.protocol.H := by
  simp only [Dim.places, eval_mul, h.inner.system, h.header]

theorem N : Dim.N.eval M ρ = D.protocol.N := congrArg₂ (· * ·) h.rows h.columns

private theorem fromKey : keyAt.Points M ρ (pk, c) :=
  h.fromCircuit.snd (by simp [h.gates, h.header, length_words_netlist, UnconditionalEncryption.gates])

private theorem dataLength (j : Fin D.lengths) :
    (Dim.dataLength (var .earlierLayout)).eval M (update ρ .earlierLayout (number j)) = (words (pk.1 j)).length := by
  have index : (var .earlierLayout).Is M (update ρ .earlierLayout (number j)) j := ⟨rfl⟩
  simp [Dim.dataLength, Dim.databases, h.layout index, h.header, h.N, Protocol.N]

theorem data {a : Formula Var} {j : Fin D.lengths} (index : a.Is M ρ j) : (dataAt a).Points M ρ (pk.1 j) :=
  h.fromKey.fst.fst.nth index h.dataLength

private theorem descriptionLength :
    (total .earlierLayout Dim.lengths (Dim.dataLength (var .earlierLayout))).eval M ρ = (words pk.1).length :=
  (eval_total h.header.2.2.1 h.dataLength).trans (length_words_table _).symm

private theorem fromOffsets : offsetsAt.Points M ρ pk.2 := h.fromKey.fst.snd h.descriptionLength

theorem offsets : offsetsAt.Points M ρ pk.2.1 := h.fromOffsets.fst

theorem alice : aliceAt.Points M ρ pk.2.2 := h.fromOffsets.snd (by simp [h.header, h.N, Protocol.N])

private theorem ciphertext : bobAt.Points M ρ c :=
  (h.fromKey.snd (n := literal (words pk).length) rfl).congr <| by
    simp only [bobAt, aliceAt, offsetsAt, dataAt, eval_add, h.descriptionLength]
    simp [eval.eq_1, h.header, h.N, h.rows, Protocol.N, add_assoc]

theorem bob : bobAt.Points M ρ c.1 := h.ciphertext.fst

theorem padded : paddedAt.Points M ρ c.2 := h.ciphertext.snd (by simp [h.header])

end Given

/-- To find the data of a layout, the machine adds up the lengths of the earlier ones. -/
theorem cost_dataAt {j : Formula Var} (noSums : j.depth = 0) : (dataAt j).cost M ρ = j.eval M ρ := by
  simp (disch := first | assumption | decide) [dataAt, cost, cost_eq_zero]

end UnconditionalEncryption.RAM
