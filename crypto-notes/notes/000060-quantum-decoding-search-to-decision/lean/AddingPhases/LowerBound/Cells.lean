import Shared.Complexity.Math.F2
import Shared.Quantum.Compressed.Cells

/-!
# The black box as a table of qubits

Each value of the box is kept in a qubit of its own, a *cell*, beside the memory `S` of the algorithm. We write each cell in a
basis of which the first vector is its initial state, and call the cell *disturbed* if it is in the second. An operation that
does not depend on some values of the box commutes with all that can be done to their cells.
-/

noncomputable section
namespace AddingPhases.LowerBound
open Complexity Matrix Finset Function Shared.Quantum
open scoped Kronecker

variable {X S : Type} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]

/-- The basis states of the cells together with the memory. -/
abbrev Joint (X S : Type) : Type := (X → F2) × S

/-! ## Counting disturbed cells

A set of cells may depend on the memory, because a superposition evaluation touches the cell that the memory names. -/

/-- The sum of the operators that apply `A` to one of the cells `V`. -/
def onCells (V : S → Finset X) (A : Op F2) : Op (Joint X S) := ∑ x, onCell x A ⊗ₖ proj (x ∈ V ·)

/-- The number of disturbed cells among `V`, which is `N` in the paper. -/
def disturbed (V : S → Finset X) (z : Joint X S) : ℕ := ∑ x ∈ V z.2, if z.1 x = 1 then 1 else 0

theorem onCells_mulVec (V : S → Finset X) (A : Op F2) (ψ : Ket (Joint X S)) (z : Joint X S) :
    (onCells V A *ᵥ ψ) z = ∑ x ∈ V z.2, (A *ᵥ fun b => ψ (update z.1 x b, z.2)) (z.1 x) := by
  have term (x : X) : (onCell x A ⊗ₖ proj (x ∈ V ·) *ᵥ ψ) z =
      if x ∈ V z.2 then (A *ᵥ fun b => ψ (update z.1 x b, z.2)) (z.1 x) else 0 := by
    rw [← Matrix.one_mul (onCell x A), ← Matrix.mul_one (proj _), mul_kronecker_mul, ← mulVec_mulVec, one_kronecker_mulVec,
      proj_mulVec, kronecker_one_mulVec, onCell_mulVec]
  rw [onCells, sum_mulVec, Finset.sum_apply]
  simp [term]

omit [Fintype S] in
theorem conjTranspose_onCells (V : S → Finset X) (A : Op F2) : (onCells V A)ᴴ = onCells V Aᴴ := by
  simp only [onCells, conjTranspose_sum, conjTranspose_kronecker, conjTranspose_onCell, conjTranspose_proj]

theorem onCells_proj (V : S → Finset X) : onCells V (proj (· = 1)) = diagonal fun z => (disturbed V z : ℂ) := by
  refine ext_ket fun z' => funext fun z => ?_
  rw [onCells_mulVec, mulVec_diagonal, disturbed, Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun x _ => by rw [proj_mulVec]; simp

omit [Fintype X] [Fintype S] [DecidableEq S] in
theorem disturbed_erase (V : S → Finset X) (x : S → X) (z : Joint X S) :
    disturbed V z = disturbed (fun s => (V s).erase (x s)) z + if x z.2 ∈ V z.2 ∧ z.1 (x z.2) = 1 then 1 else 0 := by
  by_cases h : x z.2 ∈ V z.2
  · simp only [disturbed, h, true_and, sum_erase_add _ _ h]
  · simp only [disturbed, h, false_and, ite_false, erase_eq_of_notMem h, add_zero]

/-! ## Operations that leave some cells alone -/

/-- `K` does not touch the cells `V`. -/
def Spares (K : Op (Joint X S)) (V : S → Finset X) : Prop := ∀ A, Commute K (onCells V A)

variable {K : Op (Joint X S)} {V : S → Finset X}

theorem Spares.disturbed_eq (h : Spares K V) {z z' : Joint X S} (entry : K z z' ≠ 0) : disturbed V z' = disturbed V z := by
  have := congrFun₂ (h (proj (· = 1))).eq z z'
  rw [onCells_proj, mul_diagonal, diagonal_mul, mul_comm] at this
  exact_mod_cast mul_right_cancel₀ entry this

theorem Spares.commute (h : Spares K V) (w : ℕ → ℂ) : Commute K (diagonal fun z => w (disturbed V z)) := by
  ext z z'
  rw [mul_diagonal, diagonal_mul]
  by_cases entry : K z z' = 0
  · simp [entry]
  · rw [h.disturbed_eq entry, mul_comm]

theorem Spares.conjTranspose (h : Spares K V) : Spares Kᴴ V := fun A => by
  simpa only [star_eq_conjTranspose, conjTranspose_onCells, conjTranspose_conjTranspose] using (h Aᴴ).star_star

/-! ## Operations that depend on the box -/

/-- A choice of basis for each cell. The basis vectors are the columns of a unitary. -/
structure Bases (X : Type) : Type where
  cell : X → Op F2
  isUnitary : ∀ x, IsUnitary (cell x)

variable (ρ : Bases X) (B C : (X → F2) → Op S)

/-- The change from these bases to the standard ones. -/
def Bases.change : Op (Joint X S) := tensorPi ρ.cell ⊗ₖ 1

theorem Bases.isUnitary_change : IsUnitary (ρ.change (S := S)) := (isIsometry_tensorPi ρ.isUnitary).kronecker isUnitary_one

/-- An operator, written in these bases. -/
def Bases.express : Op (Joint X S) ≃⋆ₐ[ℂ] Op (Joint X S) :=
  (Unitary.conjStarAlgAut ℂ (Op (Joint X S)) ⟨ρ.change, isUnitary_iff_mem.1 (ρ.isUnitary_change (S := S))⟩).symm

theorem Bases.express_apply (M : Op (Joint X S)) : ρ.express M = ρ.changeᴴ * M * ρ.change := by
  rw [express, Unitary.conjStarAlgAut_symm_apply, star_eq_conjTranspose]

/-- The operator that applies `B f` to the memory if the cells hold `f`, written in the bases `ρ`. -/
def Bases.lift : Op (Joint X S) := ρ.express (controlled B)

theorem Bases.lift_mul : ρ.lift (fun f => B f * C f) = ρ.lift B * ρ.lift C := by simp only [lift, ← controlled_mul, map_mul]

theorem Bases.lift_conjTranspose : ρ.lift (fun f => (B f)ᴴ) = (ρ.lift B)ᴴ := by
  rw [lift, ← conjTranspose_controlled]
  exact map_star ρ.express _

theorem Bases.lift_one : ρ.lift (fun _ => (1 : Op S)) = 1 := by rw [lift, controlled_one, map_one]

theorem Bases.lift_smul (a : ℂ) : ρ.lift (fun f => a • B f) = a • ρ.lift B := by
  have : controlled (fun f => a • B f) = a • controlled B := by ext; simp [controlled_apply]
  rw [lift, this, map_smul, lift]

theorem Bases.lift_sum {I : Type} [Fintype I] (B : I → (X → F2) → Op S) :
    ρ.lift (fun f => ∑ i, B i f) = ∑ i, ρ.lift (B i) := by
  have : controlled (fun f => ∑ i, B i f) = ∑ i, controlled (B i) := by
    ext z z'
    by_cases h : z.1 = z'.1 <;> simp [controlled_apply, Matrix.sum_apply, h]
  simp only [lift, this, map_sum]

/-- An operation that does not depend on the values of the box on `V` spares their cells. -/
theorem Bases.spares_lift (h : ∀ x f b, B f * proj (x ∈ V ·) = proj (x ∈ V ·) * B (update f x b)) : Spares (ρ.lift B) V := by
  refine fun A => Commute.sum_right _ _ _ fun x _ => ?_
  have h := h x
  generalize proj (x ∈ V ·) = P at h
  have standard (A : Op F2) : Commute (controlled B) (onCell x A ⊗ₖ P) := by
    ext ⟨f, s⟩ ⟨f', s'⟩
    have : onCell x A f f' * (B f * P) s s' = onCell x A f f' * (P * B f') s s' := by
      by_cases agree : ∀ y, y ≠ x → f y = f' y
      · rw [h f (f' x), ← eq_update_iff.2 ⟨rfl, fun y hy => (agree y hy).symm⟩]
      · rw [onCell, of_apply, ite_eq_right agree, zero_mul, zero_mul]
    simpa [Matrix.mul_apply, Fintype.sum_prod_type_right, controlled_apply, Finset.mul_sum, mul_assoc, mul_left_comm] using this
  have rotated : onCell x A ⊗ₖ P = ρ.express (onCell x (ρ.cell x * A * (ρ.cell x)ᴴ) ⊗ₖ P) := by
    rw [express_apply]
    simp only [change, conjTranspose_kronecker, ← mul_kronecker_mul, onCell_eq_tensorPi, conjTranspose_tensorPi, tensorPi_mul]
    congr 1
    · refine congrArg tensorPi (funext fun y => ?_)
      split_ifs with e
      · simp only [e, ← Matrix.mul_assoc, (ρ.isUnitary x).conjTranspose_mul, Matrix.one_mul]
        rw [Matrix.mul_assoc, (ρ.isUnitary x).conjTranspose_mul, Matrix.mul_one]
      · rw [Matrix.mul_one, (ρ.isUnitary y).conjTranspose_mul]
    · simp
  exact rotated ▸ (standard _).map ρ.express

/-- On product vectors, `lift B` averages `B f` with the weights of the two tables. -/
theorem Bases.braket_lift (u v : Ket (X → F2)) (ψ : Ket S) :
    braket (tensor u ψ) (ρ.lift B *ᵥ tensor v ψ) =
      ∑ f, star ((tensorPi ρ.cell *ᵥ u) f) * (tensorPi ρ.cell *ᵥ v) f * braket ψ (B f *ᵥ ψ) := by
  rw [lift, express_apply, ← mulVec_mulVec, ← mulVec_mulVec, ← braket_mulVec_left, change, kronecker_mulVec_tensor,
    kronecker_mulVec_tensor, one_mulVec, braket_def, Fintype.sum_prod_type]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_assoc, ← braket_smul_right, ← braket_smul_left, ← mulVec_smul]
  exact sum_congr rfl fun s _ => by rw [controlled_mulVec]; rfl

end AddingPhases.LowerBound
