import UnconditionalEncryption.Attack.RAM.Input

/-!
# With random access, a look-up takes one step for each of its bits

This is where the machine beats every circuit. It turns the bits of an address into a number, and reads the database there.
-/

noncomputable section
namespace UnconditionalEncryption.RAM
open Complexity Finset Formula
open Function (update)
set_option synthInstance.maxSize 2048

/-- Where the look-up number `lookup` of the current cell is. -/
def lookupAt : Formula Var :=
  let j := var Var.layout
  var .data + Dim.databases j + (var .current * Dim.perCell j + var .lookup) * (Dim.v j + Dim.w j)

/-- Its address, as a number. A power of two is obtained by shifting `2 ^ v`. -/
def address : Formula Var :=
  let j := var Var.layout
  total .innerBit (Dim.v j) <| input (lookupAt + var .innerBit) * operate .shiftRight (Dim.addresses j) (Dim.v j - var .innerBit)

/-- Its answer. -/
def answer : Formula Var :=
  let j := var Var.layout
  let databaseAt := var .data + var .current / Dim.N / Dim.groupSize j * (Dim.addresses j * Dim.w j)
  letIn .address address <| parity .innerBit (Dim.w j) <|
    input (databaseAt + var .address * Dim.w j + var .innerBit) * input (lookupAt + Dim.v j + var .innerBit)

/-- The current cell: its offset, plus the answers to its look-ups of all word lengths. -/
def cell : Formula Var :=
  modTwo <| input (offsetsAt + var .current) + parity .layout Dim.lengths
    (letIn .data (dataAt (var .layout)) (parity .lookup (Dim.perCell (var .layout)) answer))

namespace Given
variable {ℓ : ℕ} {M : Memory} {ρ : Var → ℕ} {D : Design ℓ} {pad : Netlist (Fin D.k) (Fin ℓ)} {pk : D.PublicKey} {c : D.Ciphertext}
  (h : Given M D pad pk c)
include h

theorem answer_is {j : Fin D.lengths} {x : (D.layout j).Data D.protocol.Cell} {u : D.Cells} {q : Fin (D.layout j).perCell}
    (layout : ρ .layout = number j) (data : Stands M.input (ρ .data) (words x)) (current : ρ .current = number u)
    (lookup : ρ .lookup = number q) : answer.Is M ρ ((D.layout j).answer x (u, q)) := by
  have atLookup {ρ' : Var → ℕ} (layout : ρ' .layout = number j) (data : Stands M.input (ρ' .data) (words x))
      (current : ρ' .current = number u) (lookup : ρ' .lookup = number q) : lookupAt.Points M ρ' (x.2 (u, q)) :=
    have dims := h.layout (a := var .layout) (ρ := ρ') ⟨layout⟩
    ((Points.mk (p := var Var.data) (ρ := ρ') data).snd (by simp [Dim.databases, dims])).apply
      (Is.pair ⟨current⟩ dims.2.2.2.1 ⟨lookup⟩) (by simp [dims])
  have address_eq : address.eval M ρ = number (x.2 (u, q)).1 := by
    refine eval_total (ι := Fin (D.layout j).v) (h.layout (a := var .layout) (ρ := ρ) ⟨layout⟩).2.1 fun i => ?_
    have dims := h.layout (a := var .layout) (ρ := update ρ .innerBit (number i)) ⟨layout⟩
    have digit := (atLookup (ρ' := update ρ .innerBit (number i)) layout data current lookup).fst.read (a := var .innerBit)
      (i := i) ⟨rfl⟩
    refine congrArg₂ (· * ·) digit.eq ?_
    rw [eval, eval_sub, dims.2.1, dims.2.2.1]
    change (2 ^ _) >>> (_ - i.val) = _
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_div (Nat.sub_le ..) two_pos, Nat.sub_sub_self i.2.le]
  refine .letIn address_eq <|
    .parity (ι := Fin (D.layout j).w) (h.layout (a := var .layout) (ρ := update ρ .address _) ⟨layout⟩).1 fun i => ?_
  let ρ' := update (update ρ .address (number (x.2 (u, q)).1)) .innerBit (number i)
  have dims := h.layout (a := var .layout) (ρ := ρ') ⟨layout⟩
  have bit : (var .innerBit).Is M ρ' i := ⟨rfl⟩
  have group : (var Var.current / Dim.N / Dim.groupSize (var .layout)).Is M ρ' ((D.layout j).group u.1) := by
    have execution : number u / D.protocol.N = u.1 :=
      congrArg (·.1.val) (finProdFinEquiv.symm_apply_apply (u.1, FinEnum.equiv u.2))
    exact ⟨by rw [eval_div, eval_div, h.N, dims.2.2.2.2.2, show eval M ρ' (var .current) = _ from current, execution]; rfl⟩
  have database := (Points.mk (p := var Var.data) (ρ := ρ') data).fst.apply
    (n := Dim.addresses (var .layout) * Dim.w (var .layout)) group (by simp [dims])
  have word := database.apply (a := var .address) (i := (x.2 (u, q)).1) (n := Dim.w (var .layout)) ⟨rfl⟩ (by simp [dims])
  have mask := (atLookup (ρ' := ρ') layout data current lookup).snd (n := Dim.v (var .layout)) (by simp [dims])
  exact (word.read bit).mul (mask.read bit)

theorem cell_is {u : D.Cells} (current : ρ .current = number u) : cell.Is M ρ (D.table pk.1 pk.2.1 u.1 u.2) :=
  Is.add (h.offsets.read (i := u) ⟨current⟩) <| .parity (ι := Fin D.lengths) h.header.2.2.1 fun j =>
    .letIn rfl <| .parity (ι := Fin (D.layout j).perCell) (h.layout (j := j) ⟨rfl⟩).2.2.2.1 fun _ =>
      h.answer_is rfl (h.data (a := var .layout) (ρ := update ρ .layout (number j)) (j := j) ⟨rfl⟩).stands current rfl

theorem cost_cell : cell.cost M ρ = D.cellCost := by
  have oneLookup {ρ : Var → ℕ} (j : Fin D.lengths) (layout : ρ .layout = number j) :
      answer.cost M ρ = (D.layout j).v + (D.layout j).w := by
    have w (a) := (h.layout (a := var .layout) (ρ := update ρ .address a) ⟨layout⟩).1
    simp (disch := decide) [answer, address, parity, modTwo, cost, cost_eq_zero, w, h.layout (a := var .layout) (ρ := ρ) ⟨layout⟩]
  simp (disch := decide) only [cell, offsetsAt, parity, modTwo, cost, cost_add, cost_dataAt, cost_eq_zero, h.header,
    add_zero, zero_add]
  rw [← Fin.sum_univ_eq_sum_range, Design.cellCost]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  rw [sum_congr rfl fun _ _ => congrArg (· + 1) (oneLookup j rfl), (h.layout (j := j) ⟨rfl⟩).2.2.2.1, sum_const, card_range]
  rfl

end Given
end UnconditionalEncryption.RAM
