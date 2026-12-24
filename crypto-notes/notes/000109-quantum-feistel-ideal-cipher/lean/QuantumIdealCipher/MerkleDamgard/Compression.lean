import QuantumIdealCipher.Equivalence.Words
import QuantumIdealCipher.Background.ActsOn
import QuantumIdealCipher.Gates.Steps
import Shared.Quantum.Compressed.Cells

/-! # One cell of a compressed oracle, from Hadamard and Toffoli gates

Compression exchanges an empty cell with the uniform superposition. In the Hadamard basis that is a classical swap, but
the Hadamard gates must be applied only if the cell is occupied. Toffoli gates can control Hadamard gates in pairs:
apply one to the first qubit, swap the qubits if the control is set, and do both again. So the cells have an even number
of bits. -/

noncomputable section
namespace QuantumIdealCipher.MerkleDamgard
open Matrix Shared.Quantum Complexity
open scoped Kronecker
variable {α : Type} {e : α → Complexity.Tree} {F : α → Type} {O : ∀ a, F a → QGate}

/-! ## Operators under the control of one bit -/

section
variable {Z : Type} [DecidableEq Z]

/-- Applies `U` if the bit is set. -/
def ifSet (U : Op Z) : Op (Bool × Z) := controlled fun set => if set then U else 1

theorem ifSet_basisMap (g : Z → Z) : ifSet (basisMap g) = basisMap fun p => (p.1, if p.1 then g p.2 else p.2) := by
  ext ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> simp [ifSet, basisMap_apply, controlled_apply, Matrix.one_apply]

/-- Of `V U V`, only the middle factor needs the control. -/
theorem ifSet_conj [Fintype Z] {U V : Op Z} (twice : V * V = 1) :
    ifSet (V * U * V) = (1 : Op Bool) ⊗ₖ V * (ifSet U * (1 : Op Bool) ⊗ₖ V) := by
  simp only [ifSet, ← controlled_const (α := Bool), controlled_mul]
  exact congrArg controlled (funext fun set => by cases set <;> simp [Matrix.mul_assoc, twice])

end

theorem efficient_ifSet {Z : α → Type} [∀ a, Coded (Z a)] [∀ a, Fintype (Z a)] [∀ a, DecidableEq (Z a)]
    (g : ∀ a, Z a → Z a) (twice : ∀ a z, g a (g a z) = z) (hZ : Stored e Z := by polytime)
    (hg : PTime (ext e Z) fun p => g p.1 p.2 := by polytime) :
    EfficientOp e O True (fun a _ => ifSet (basisMap (g a))) fun _ => 0 := by
  have stored := (Stored.const Bool).prod hZ
  simp only [ifSet_basisMap]
  refine .classical (.of_inverse (fun a p => (p.1, if p.1 then g a p.2 else p.2)) ?_) stored stored
  rintro a ⟨_ | _, z⟩ <;> simp [twice]

/-! ## A cell as a flag and two half words -/

section
variable {h : ℕ}

abbrev Cell (h : ℕ) : Type := Bool × Word h × Word h

def writeCell (cell : Option (Word (h + h))) : Cell h := cell.elim (false, 0) fun x => (true, outerPart x, innerPart x)

def readCell (p : Cell h) : Option (Word (h + h)) := if p.1 then some (Fin.append p.2.1 p.2.2) else none

@[simp] theorem readCell_writeCell (cell : Option (Word (h + h))) : readCell (writeCell cell) = cell := by
  cases cell <;> simp [readCell, writeCell]

@[simp] theorem writeCell_inj {cell cell' : Option (Word (h + h))} : writeCell cell = writeCell cell' ↔ cell = cell' :=
  (Function.LeftInverse.injective readCell_writeCell).eq_iff

def hadamards (h : ℕ) : Op (Word h) := tensorPi fun _ => hadamardBit

theorem hadamards_mul_self : hadamards h * hadamards h = 1 := by simp [hadamards, tensorPi_mul, hadamardBit_mul_self]

theorem hadamards_zero_mul (x y : Word h) : hadamards h x 0 * hadamards h y 0 = (((2 : ℝ) ^ h)⁻¹ : ℝ) := by
  have each (a b : F2) : hadamardBit a 0 * hadamardBit b 0 = ((2 : ℝ)⁻¹ : ℝ) := by
    simp only [hadamardBit_apply, mul_zero, phase.map_zero_eq_one, one_div, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt zero_le_two, Complex.ofReal_inv]
  simp only [hadamards, tensorPi_apply, ← Finset.prod_mul_distrib, Pi.zero_apply, each]
  simp

/-- Hadamard gates on both halves of the cell, if it is occupied. -/
def ifOccupied (h : ℕ) : Op (Cell h) := ifSet (hadamards h ⊗ₖ hadamards h)

/-- Hadamard gates on the first half, and then a swap of the halves if the cell is occupied. -/
def halfTurn (h : ℕ) : Op (Cell h) := ifSet (basisMap Prod.swap) * (1 : Op Bool) ⊗ₖ (hadamards h ⊗ₖ (1 : Op (Word h)))

theorem ifOccupied_eq : ifOccupied h = halfTurn h * halfTurn h := by
  have other : basisMap Prod.swap * hadamards h ⊗ₖ (1 : Op (Word h)) * basisMap Prod.swap =
      (1 : Op (Word h)) ⊗ₖ hadamards h := by
    rw [mul_basisMap]
    ext x y
    have column := basisMap_mulVec_of_involutive Prod.swap_swap fun x => (hadamards h ⊗ₖ (1 : Op (Word h))) x y.swap
    exact (congrFun column x).trans (mul_comm _ _)
  simp only [ifOccupied, halfTurn, ifSet, ← controlled_const (α := Bool), controlled_mul]
  refine congrArg controlled (funext fun occupied => ?_)
  cases occupied
  · simp [← mul_kronecker_mul, hadamards_mul_self]
  · simp only [ite_true, ← Matrix.mul_assoc, other, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem ifOccupied_mul_self : ifOccupied h * ifOccupied h = 1 := by
  rw [ifOccupied, ifSet, controlled_mul, ← controlled_one (α := Bool)]
  exact congrArg controlled (funext fun b => by cases b <;> simp [← mul_kronecker_mul, hadamards_mul_self])

theorem conjTranspose_ifOccupied : (ifOccupied h)ᴴ = ifOccupied h := by
  rw [ifOccupied, ifSet, conjTranspose_controlled]
  refine congrArg controlled (funext fun occupied => ?_)
  cases occupied <;> simp [conjTranspose_kronecker, hadamards, conjTranspose_tensorPi, conjTranspose_hadamardBit]

/-! ## Compression -/

/-- Exchanges the empty cell with the cell that holds zero. -/
def flipIfZero (p : Cell h) : Cell h := (if p.2 = 0 then !p.1 else p.1, p.2)

/-- The empty cell minus the uniform superposition of the occupied ones. -/
def axis (h : ℕ) : Ket (Cell h) := fun p => if p.1 then -(((2 : ℝ) ^ h)⁻¹ : ℝ) else ket 0 p.2

theorem ifOccupied_conj : ifOccupied h * basisMap flipIfZero * ifOccupied h = 1 - ketbra (axis h) (axis h) := by
  have flip : basisMap (flipIfZero (h := h)) =
      1 - ketbra (ket (false, 0) - ket (true, 0)) (ket (false, 0) - ket (true, 0)) := by
    ext ⟨b, x⟩ ⟨c, y⟩
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> cases b <;> cases c <;>
      simp [flipIfZero, basisMap_apply, ketbra_apply, ket_def, Matrix.one_apply, hx, hy, eq_comm (b := y)]
  rw [flip, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ifOccupied_mul_self, mul_ketbra, ketbra_mul,
    conjTranspose_ifOccupied]
  refine congrArg (fun d => 1 - ketbra d d) (funext fun ⟨occupied, x⟩ => ?_)
  rw [mulVec_sub, mulVec_ket, mulVec_ket]
  cases occupied <;> simp [ifOccupied, ifSet, axis, controlled_apply, Matrix.one_apply, ket_def, hadamards_zero_mul]

theorem axis_writeCell (cell : Option (Word (h + h))) :
    axis h (writeCell cell) = ket none cell - uniformCell (Word (h + h)) cell := by
  have count : (Fintype.card (Word (h + h)) : ℝ) = 2 ^ h * 2 ^ h := by simp [pow_add]
  have root : √(Fintype.card (Word (h + h)) : ℝ) = 2 ^ h := by rw [count, Real.sqrt_mul_self (by positivity)]
  cases cell
  · simp [axis, writeCell, ket_def, uniformCell]
  · simp only [axis, writeCell, Option.elim_some, uniformCell, uniformKet, root, ket_def, reduceCtorEq, ↓reduceIte,
      zero_sub]

/-- The reflection leads from cells to cells. -/
theorem exists_writeCell {p : Cell h} {cell} (nonzero : (1 - ketbra (axis h) (axis h) : Op _) p (writeCell cell) ≠ 0) :
    ∃ cell', writeCell cell' = p := by
  obtain ⟨_ | _, x⟩ := p
  · by_cases zero : x = 0
    · exact ⟨none, zero ▸ rfl⟩
    · exact ⟨cell, by_contra fun other => nonzero (by simp [ketbra_apply, axis, ket_def, zero, Ne.symm other])⟩
  · exact ⟨some (Fin.append x.1 x.2), by simp [writeCell]⟩

end

theorem efficient_ifOccupied {h : α → ℕ} (hh : PTime e h) :
    EfficientOp e O True (fun a _ => ifOccupied (h a)) fun _ => 0 := by
  have gates := EfficientOp.tensorPi (O := O) (U := fun _ => hadamardBit) (.fin hh) (.const _) .hadamard
  have swap := efficient_ifSet (e := e) (O := O) (fun a (p : Word (h a) × Word (h a)) => (p.2, p.1)) fun _ _ => rfl
  have half := ((gates.kronecker_one gates.input).one_kronecker (.const Bool)).comp swap
  exact (half.comp half).congr (fun _ _ => ifOccupied_eq) fun _ => rfl

theorem efficient_compression {h : α → ℕ} (hh : PTime e h) :
    EfficientOp e O True (fun a _ => ifSet (compression (Word (h a + h a)))) fun _ => 0 := by
  have basis := (efficient_ifOccupied (O := O) hh).one_kronecker (.const Bool)
  have flip := efficient_ifSet (e := e) (O := O) (fun a => flipIfZero (h := h a)) fun _ p => by
    by_cases zero : p.2 = 0 <;> simp [flipIfZero, zero, Prod.ext_iff (y := p)]
  have reflect : EfficientOp e O True (fun a _ => ifSet (1 - ketbra (axis (h a)) (axis (h a)))) fun _ => 0 :=
    ((basis.comp flip).comp basis).congr (fun _ _ => by rw [← ifOccupied_conj, ifSet_conj ifOccupied_mul_self])
      fun _ => rfl
  have embeds : PEmbedding e fun a (p : Bool × Option (Word (h a + h a))) => (p.1, writeCell p.2) :=
    .of_inverse (fun _ p => (p.1, readCell p.2)) (by simp) (by polytime) (by polytime)
  refine reflect.restrict embeds embeds (by ptime) (by ptime) ?_ ?_
  · rintro a - ⟨_ | _, cell'⟩ ⟨_ | _, cell⟩ <;>
      simp only [ifSet, controlled_apply, compression, Matrix.sub_apply, ketbra_apply, Matrix.one_apply, writeCell_inj,
        axis_writeCell, Pi.sub_apply, reduceCtorEq, ↓reduceIte]
  · rintro a - ⟨set', p⟩ ⟨set, cell⟩ nonzero
    suffices ∃ cell', writeCell cell' = p from this.elim fun cell' same => ⟨(set', cell'), same ▸ rfl⟩
    replace nonzero := (ite_ne_right_iff.1 nonzero).2
    cases set'
    · exact ⟨cell, by_contra fun other => nonzero (one_apply_ne (Ne.symm other))⟩
    · exact exists_writeCell nonzero

/-! ## A query to one cell -/

/-- If the bit is set, adds the value of a cell to the response: decompress, read, compress. -/
def cellQuery (A : Type) [Fintype A] [DecidableEq A] [AddCommGroup A] : Op (Bool × A × Option A) :=
  ifSet ((1 : Op A) ⊗ₖ compression A * basisMap (fun p : A × Option A => (p.1 + p.2.getD 0, p.2)) *
    (1 : Op A) ⊗ₖ compression A)

theorem efficient_cellQuery {w : α → ℕ} (hw : PTime e w) (even : ∀ a, w a % 2 = 0) :
    EfficientOp e O True (fun a _ => cellQuery (Word (w a))) fun _ => 0 := by
  obtain ⟨h, hh, rfl⟩ : ∃ h : α → ℕ, PTime e h ∧ w = fun a => h a + h a :=
    ⟨fun a => w a / 2, by ptime, funext fun a => by grind⟩
  have compress : EfficientOp e O True
      (fun a _ => ifSet ((1 : Op (Word (h a + h a))) ⊗ₖ compression (Word (h a + h a)))) fun _ => 0 := by
    refine ((efficient_compression hh).one_kronecker (Y := fun a => Word (h a + h a)) (by ptime)).rename
      (fun _ p => (p.2.1, p.1, p.2.2)) (fun _ p => (p.2.1, p.1, p.2.2)) (fun _ _ => rfl) (fun _ _ => rfl) ?_
    rintro a - ⟨_ | _, _, _⟩ ⟨_ | _, _, _⟩ <;> simp [ifSet, controlled_apply, Matrix.one_apply, ← ite_and, and_comm]
  have add := efficient_ifSet (e := e) (O := O)
    (fun a (p : Word (h a + h a) × Option (Word (h a + h a))) => (p.1 + p.2.getD 0, p.2))
    (by simp [add_add_cancel_right])
  refine ((compress.comp add).comp compress).congr (fun _ _ => ?_) fun _ => rfl
  simp only [cellQuery, ifSet, controlled_mul]
  exact congrArg controlled (funext fun set => by cases set <;> simp [Matrix.mul_assoc])

end QuantumIdealCipher.MerkleDamgard
