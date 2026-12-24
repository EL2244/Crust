import SearchToDecision.Definitions
import SearchToDecision.Analysis.Mean

/-!
# The group of monomial maps

A monomial map `g` acts on a generator matrix `Y` as `Y * g.matrix`. This file has the group law, the subgroup that fixes a set
of columns, and the two symmetries that a function of generator matrices can have.
-/

noncomputable section
namespace SearchToDecision
open Matrix

variable {F ρ ι : Type} [Field F]

namespace MonomialMap

instance : Group (MonomialMap F ι) where
  mul g h := ⟨g.perm * h.perm, fun j => g.scalar (h.perm j) * h.scalar j⟩
  one := ⟨1, fun _ => 1⟩
  inv g := ⟨g.perm⁻¹, fun j => (g.scalar (g.perm⁻¹ j))⁻¹⟩
  mul_assoc _ _ _ := MonomialMap.ext (mul_assoc _ _ _) (funext fun _ => mul_assoc _ _ _)
  one_mul _ := MonomialMap.ext (one_mul _) (funext fun _ => one_mul _)
  mul_one _ := MonomialMap.ext (mul_one _) (funext fun _ => mul_one _)
  inv_mul_cancel g := MonomialMap.ext (inv_mul_cancel _) (funext fun j =>
    show (g.scalar (g.perm.symm (g.perm j)))⁻¹ * g.scalar j = 1 by simp)

variable (g h : MonomialMap F ι) (j : ι)

@[simp] theorem mul_perm : (g * h).perm = g.perm * h.perm := rfl
@[simp] theorem mul_scalar : (g * h).scalar j = g.scalar (h.perm j) * h.scalar j := rfl
@[simp] theorem one_perm : (1 : MonomialMap F ι).perm = 1 := rfl
@[simp] theorem one_scalar : (1 : MonomialMap F ι).scalar j = 1 := rfl
@[simp] theorem inv_perm : g⁻¹.perm = g.perm.symm := rfl
@[simp] theorem inv_scalar : g⁻¹.scalar j = (g.scalar (g.perm.symm j))⁻¹ := rfl

variable (F) in
/-- The monomial maps that neither move nor rescale the columns in `B`. -/
def fixing (B : Finset ι) : Subgroup (MonomialMap F ι) where
  carrier := {g | ∀ j ∈ B, g.perm j = j ∧ g.scalar j = 1}
  one_mem' _ _ := ⟨rfl, rfl⟩
  mul_mem' {g h} hg hh j hj := by simp [hg j hj, hh j hj]
  inv_mem' {g} hg j hj := by
    have : g.perm.symm j = j := g.perm.symm_apply_eq.2 (hg j hj).1.symm
    simp [this, hg j hj]

variable {g h} {A B : Finset ι}

theorem mem_fixing : g ∈ fixing F B ↔ ∀ j ∈ B, g.perm j = j ∧ g.scalar j = 1 := Iff.rfl

theorem fixing_anti (sub : A ⊆ B) (hg : g ∈ fixing F B) : g ∈ fixing F A := fun j hj => hg j (sub hj)

/-- Two maps that agree on `B` differ by a map that fixes `B`. -/
theorem inv_mul_mem_fixing (same : ∀ j ∈ B, h.perm j = g.perm j ∧ h.scalar j = g.scalar j) : g⁻¹ * h ∈ fixing F B :=
  fun j hj => by simp [same j hj]

variable [Fintype ι] [DecidableEq ι] (g h)

@[simp] theorem mul_matrix_apply (Y : Matrix ρ ι F) (r : ρ) : (Y * g.matrix) r j = Y r (g.perm j) * g.scalar j := by
  simp [Matrix.mul_apply, matrix]

@[simp] theorem vecMul_matrix_apply (v : ι → F) : (v ᵥ* g.matrix) j = v (g.perm j) * g.scalar j := by
  simp [Matrix.vecMul, dotProduct, matrix]

theorem matrix_mul : (g * h).matrix = g.matrix * h.matrix := by
  ext i j
  rw [mul_matrix_apply]
  by_cases same : i = g.perm (h.perm j) <;> simp [matrix, same]

omit [Fintype ι] in
@[simp] theorem matrix_one : (1 : MonomialMap F ι).matrix = 1 := by
  ext i j
  by_cases same : i = j <;> simp [matrix, Matrix.one_apply, same]

@[simp] theorem matrix_mul_inv : g.matrix * g⁻¹.matrix = 1 := by rw [← matrix_mul, mul_inv_cancel, matrix_one]
@[simp] theorem matrix_inv_mul : g⁻¹.matrix * g.matrix = 1 := by rw [← matrix_mul, inv_mul_cancel, matrix_one]

theorem isUnit_matrix : IsUnit g.matrix := .of_mul_eq_one _ g.matrix_mul_inv

theorem mul_matrix_mul (Y : Matrix ρ ι F) : Y * g.matrix * h.matrix = Y * (g * h).matrix := by
  rw [matrix_mul, Matrix.mul_assoc]

end MonomialMap

open MonomialMap

/-! ## Invertible operations preserve the uniform distribution -/

theorem mean_unit_mul [Finite F] [Fintype ρ] [DecidableEq ρ] [Finite ι] {S : Matrix ρ ρ F} (hS : IsUnit S)
    (f : Matrix ρ ι F → ℝ) : 𝔼 Y : Matrix ρ ι F, f (S * Y) = 𝔼 Y, f Y := by
  obtain ⟨S, rfl⟩ := hS
  exact mean_of_leftInverse _ (S.inv * ·) (fun Y => by rw [← Matrix.mul_assoc, S.inv_val, Matrix.one_mul]) f

theorem mean_mul_unit [Finite F] [Finite ρ] [Fintype ι] [DecidableEq ι] {S : Matrix ι ι F} (hS : IsUnit S)
    (f : Matrix ρ ι F → ℝ) : 𝔼 Y : Matrix ρ ι F, f (Y * S) = 𝔼 Y, f Y := by
  obtain ⟨S, rfl⟩ := hS
  exact mean_of_leftInverse _ (· * S.inv) (fun Y => by rw [Matrix.mul_assoc, S.val_inv, Matrix.mul_one]) f

/-! ## Symmetries of a function -/

/-- `y` is unchanged by invertible row operations, so it is a function of the code that its argument generates. -/
def RowInvariant [Fintype ρ] [DecidableEq ρ] (y : Matrix ρ ι F → ℝ) : Prop :=
  ∀ (S : Matrix ρ ρ F) Y, IsUnit S → y (S * Y) = y Y

variable [Fintype ι] [DecidableEq ι] {y : Matrix ρ ι F → ℝ} {A B : Finset ι}

/-- `y` is unchanged by the monomial maps that fix the marked columns `B`. -/
def Marked (y : Matrix ρ ι F → ℝ) (B : Finset ι) : Prop := ∀ g ∈ fixing F B, ∀ Y, y (Y * g.matrix) = y Y

theorem Marked.mono (hy : Marked y A) (sub : A ⊆ B) : Marked y B := fun g hg => hy g (fixing_anti sub hg)

/-- The value at `Y g` depends only on what `g` puts in the marked columns. -/
theorem Marked.eq_of_agree (hy : Marked y B) {g h : MonomialMap F ι}
    (same : ∀ j ∈ B, h.perm j = g.perm j ∧ h.scalar j = g.scalar j) (Y : Matrix ρ ι F) :
    y (Y * h.matrix) = y (Y * g.matrix) := by
  rw [← hy _ (inv_mul_mem_fixing same) (Y * g.matrix), mul_matrix_mul, mul_inv_cancel_left]

theorem Marked.monomial (hy : Marked y B) (g : MonomialMap F ι) : Marked (fun Y => y (Y * g.matrix)) (B.image g.perm) := by
  intro h hh Y
  simp only [mul_matrix_mul]
  exact hy.eq_of_agree (fun j hj => by simp [hh _ (Finset.mem_image_of_mem _ hj)]) Y

variable [Finite F]

/-- The mean of `y (Y g)` over the monomial maps `g` that fix `A`. -/
def sym (A : Finset ι) (y : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) : ℝ := 𝔼 g : fixing F A, y (Y * g.1.matrix)

theorem marked_sym (A : Finset ι) (y : Matrix ρ ι F → ℝ) : Marked (sym A y) A := fun g hg Y => by
  simp only [sym, mul_matrix_mul]
  exact mean_mul_left (⟨g, hg⟩ : fixing F A) fun h => y (Y * h.1.matrix)

theorem mean_sym [Finite ρ] (A : Finset ι) (y : Matrix ρ ι F → ℝ) : 𝔼 Y, sym A y Y = 𝔼 Y, y Y := by
  simp only [sym]
  rw [Law.ex_comm]
  simp only [mean_mul_unit (isUnit_matrix _), Law.ex_const]

end SearchToDecision
